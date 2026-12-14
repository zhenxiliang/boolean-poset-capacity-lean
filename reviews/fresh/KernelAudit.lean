/- Adapted from the independent kernel check in research8/review/clean.
   Required Notice: Copyright (c) 2026 甄喜亮、胡涵
   https://polyformproject.org/licenses/noncommercial/1.0.0 -/
import Lean.CoreM
import Lean.Util.FoldConsts
open Lean

namespace Review
def ensure (b : Bool) (s : String) : IO Unit := do
  unless b do throw (IO.userError s)

def children (ci : ConstantInfo) : Array Name := Id.run do
  let mut a := ci.type.getUsedConstants
  if let some v := ci.value? true then a := a ++ v.getUsedConstants
  match ci with
  | .inductInfo i => return a ++ i.all.toArray ++ i.ctors.toArray
  | .ctorInfo c => return a.push c.induct
  | .recInfo r =>
    a := a ++ r.all.toArray
    for rule in r.rules do
      a := (a.push rule.ctor) ++ rule.rhs.getUsedConstants
    return a
  | _ => return a

abbrev Table := Std.HashMap Name ConstantInfo

def walk (e : Environment) (initial : Array Name) (label : String) : IO Table := do
  let mut todo := initial
  let mut seen : Table := {}
  let mut axioms : Array Name := #[]
  let mut unsafeCount := 0
  let kernel := e.checked.get
  repeat
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n then continue
    let some v := kernel.find? n | throw (IO.userError s!"unresolved {n}")
    seen := seen.insert n v
    if v.isUnsafe || v.isPartial then
      IO.println s!"runtimeDependency {label} {n}"
      unsafeCount := unsafeCount + 1
    if v.isAxiom then
      axioms := axioms.push n
      ensure (#[`propext,`Quot.sound,`Classical.choice].contains n) s!"forbidden axiom {n}"
    for c in children v do todo := todo.push c
  IO.println s!"closure {label} {initial.size} {seen.size} {unsafeCount} {axioms}"
  (← IO.getStdout).flush
  ensure (unsafeCount == 0) s!"unsafe dependency in {label}"
  return seen

def checkedAdd (k : Kernel.Environment) (d : Declaration) : IO Kernel.Environment := do
  match k.addDeclCore 0 d none with
  | .ok k' => return k'
  | .error ex =>
    IO.println s!"failed {d.getNames}"
    throw (IO.userError (← ex.toMessageData {} |>.toString))

partial def submit (t : Table) (k : Kernel.Environment) (n : Name) :
    IO Kernel.Environment := do
  if (k.find? n).isSome then return k
  let some ci := t[n]? | throw (IO.userError s!"not in closure {n}")
  match ci with
  | .quotInfo _ =>
    return ← checkedAdd (← submit t k `Eq) .quotDecl
  | .ctorInfo c => return ← submit t k c.induct
  | .recInfo r => return ← submit t k r.all.head!
  | .inductInfo i =>
    let mut next := k
    let mut block : Array InductiveType := #[]
    for name in i.all do
      let v := t[name]!.inductiveVal!
      let mut ctors : Array Constructor := #[]
      for c in v.ctors do
        ctors := ctors.push ⟨c,t[c]!.type⟩
      for ty in #[v.type] ++ ctors.map (·.type) do
        for dep in ty.getUsedConstants do
          unless i.all.contains dep do next ← submit t next dep
      block := block.push ⟨name,v.type,ctors.toList⟩
    return ← checkedAdd next (.inductDecl i.levelParams i.numParams block.toList false)
  | _ =>
    let mut next := k
    for dep in children ci do
      next ← submit t next dep
    match ci with
    | .thmInfo v => checkedAdd next (.thmDecl v)
    | .defnInfo v => checkedAdd next (.defnDecl v)
    | .opaqueInfo v => checkedAdd next (.opaqueDecl v)
    | .axiomInfo v => checkedAdd next (.axiomDecl v)
    | _ => throw (IO.userError "unexpected declaration kind")

deriving instance BEq for InductiveVal, QuotKind, QuotVal

def compareDecl (x y : ConstantInfo) : Bool :=
  match x, y with
  | .thmInfo a, .thmInfo b => a == b
  | .defnInfo a, .defnInfo b => a == b
  | .opaqueInfo a, .opaqueInfo b => a == b
  | .axiomInfo a, .axiomInfo b => a == b
  | .inductInfo a, .inductInfo b => a == b
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b => a == b
  | .quotInfo a, .quotInfo b => a == b
  | _, _ => false

def replay (t : Table) : IO Unit := do
  let init ← importModules #[{module := `Init}] {} (trustLevel := 0) (loadExts := false)
  let empty ← mkEmptyEnvironment 0
  let mut kernel := empty.checked.get
  let mut existing := 0
  for (n,ci) in t do
    if (kernel.find? n).isSome then existing := existing + 1
    if let some orig := init.checked.get.find? n then
      ensure (compareDecl orig ci) s!"different Init entry {n}"
    else ensure (!ci.isAxiom) s!"axiom not in Init {n}"
  ensure (existing == 0) "kernel not empty"
  for n in #[`Eq,`Quot,`Nat,`String] do
    if t.contains n then kernel ← submit t kernel n
  let mut done := 0
  for (n,_) in t do
    kernel ← submit t kernel n
    done := done + 1
    if done % 10000 == 0 then
      IO.println s!"checkpoint {done}"
      (← IO.getStdout).flush
  for (n,ci) in t do
    let some v := kernel.find? n | throw (IO.userError s!"missing in kernel {n}")
    ensure (compareDecl ci v) s!"replayed declaration differs {n}"
  IO.println s!"replay {t.size} {existing}"

def run (modules : Array Name) : IO Unit := do
  let e ← importModules #[{module := `ProofAudit}] {} (trustLevel := 0) (loadExts := false)
  let mut count := 0
  let mut project : Table := {}
  let mut proofs := #[]
  let mut safe := #[]
  for (m, data) in e.header.moduleNames.zip e.header.moduleData do
    if !modules.contains m then
      IO.println s!"external {m}"
      continue
    count := count + 1
    for imp in data.imports do
      IO.println s!"import {m} {imp.module} {imp.runtimeOnly}"
    let mut thms := 0
    let mut runtime := 0
    for ci in data.constants do
      let n := ci.name
      let some visible := e.checked.get.find? n | throw (IO.userError s!"missing from imports {n}")
      ensure (compareDecl visible ci) s!"different loaded declaration {n}"
      if let some prev := project[n]? then
        ensure (ci.isTheorem && compareDecl prev ci) s!"different declarations for {n}"
        IO.println s!"duplicate {m} {n}"
      project := project.insert n ci
      if ci.isTheorem then
        proofs := proofs.push n
        thms := thms + 1
      if ci.isPartial || ci.isUnsafe then
        IO.println s!"runtime {m} {n} {ci.isPartial} {ci.isUnsafe} {ci.isAxiom}"
        runtime := runtime + 1
      else
        ensure (!ci.isAxiom) s!"local safe axiom {m} {n}"
        safe := safe.push n
    IO.println s!"module {m} {data.constants.size} {thms} {runtime} {data.extraConstNames.size}"
  ensure (count == modules.size) "missing modules"
  IO.println s!"project {count} {project.size} {proofs.size} {safe.size}"
  let proofGraph ← walk e proofs "allTheorems"
  for (n,ci) in project do
    if ci.isTheorem then IO.println s!"theorem {n}"
    if !ci.isUnsafe && !ci.isPartial then
      unless proofGraph.contains n do IO.println s!"extraSafe {n}"
  let all ← walk e safe "allSafeDeclarations"
  for n in #[
    `Route.packing,
    `Route.theorem_A,
    `Route.corollary_A1,
    `Route.theorem_B,
    `Route.theorem_C,
    `Route.exact_one,
    `LargeBlock.leading_one,
    `Blocks.Lambda_invariant,
    `Blocks.rStar_invariant,
    `Route.independent_exact,
    `Route.dyadic_iff,
    `Slots.discrete,
    `LongChains.Critical.criterion,
    `LongChains.Critical.critical_window,
    `OrdRanks.compute_G,
    `OrdRanks.linear_term,
    `OrdRanks.spectrum,
    `OrdRanks.joint_spectrum,
    `Boxes.copy_limit,
    `OrdRanks.BoxesGap.linear_gap] do
    ensure ((project[n]?.map ConstantInfo.isTheorem).getD false) s!"missing theorem {n}"
    let _ ← walk e #[n] n.toString
  IO.println "starting replay"
  (← IO.getStdout).flush
  replay all
end Review

def main (args : List String) : IO Unit := do
  let init ← importModules #[{module := `Init}] {} (trustLevel := 0) (loadExts := false)
  for n in #[`sorryAx,`Lean.ofReduceBool,`Lean.ofReduceNat] do
    let result ← (Review.walk init #[n] "negative").toBaseIO
    match result with
    | .ok _ => throw (IO.userError s!"accepted {n}")
    | .error e =>
      Review.ensure (e.toString == s!"forbidden axiom {n}") s!"wrong error {e}"
      IO.println s!"PASS rejected {n}"
  let bad : TheoremVal := {name := `invalidWitness, levelParams := [], type := mkConst `False, value := mkConst `True.intro}
  let k := init.checked.get
  match k.addDeclCore 0 (.thmDecl bad) none with
  | .error (.declTypeMismatch ..) => IO.println "PASS kernel rejects True.intro at type False"
  | _ => throw (IO.userError "wrong type check result")
  let good := {bad with name := `validWitness, type := mkConst `True}
  let checked ← Review.checkedAdd k (.thmDecl good)
  Review.ensure ((checked.find? good.name).isSome) "expected successful check"
  IO.println "PASS kernel accepts True.intro at type True"
  Review.run (args.toArray.map String.toName)
  IO.println "PASS"
