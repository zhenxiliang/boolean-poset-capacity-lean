import Lean.Replay

/- This program never imports the project. It reads each project object as data and
   submits all safe declarations for checking in a new kernel environment. -/
open Lean

private def ensure (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def closure (env : Environment) (seeds : Array Name) : IO Unit := do
  let mut todo := seeds
  let mut checked : NameHashSet := {}
  let mut axioms : Array Name := #[]
  let kenv := env.checked.get
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if checked.contains n then continue
    checked := checked.insert n
    let some c := kenv.find? n | throw (IO.userError s!"Unresolved reference {n}")
    ensure (!c.isUnsafe && !c.isPartial) s!"Unsafe or partial dependency {n}"
    if c.isAxiom then
      ensure ([`propext, `Classical.choice, `Quot.sound].contains n) s!"Extra axiom {n}"
      axioms := axioms.push n
    todo := todo ++ c.type.getUsedConstants
    if let some v := c.value? true then todo := todo ++ v.getUsedConstants
    if let .inductInfo v := c then todo := todo ++ v.ctors.toArray
    if let .recInfo v := c then
      todo := todo ++ v.all.toArray
      for r in v.rules do todo := (todo.push r.ctor) ++ r.rhs.getUsedConstants
  IO.println s!"Closure {checked.size} constants, axioms {axioms.qsort Name.quickLt}"

def main (args : List String) : IO Unit := do
  let mut external : Array Import := #[]
  let mut previous : NameHashSet := {}
  let mut modules : Array (Name × ModuleData) := #[]
  for raw in args do
    let name := raw.toName
    ensure (!previous.contains name) s!"Repeated module {name}"
    let (d, _) ← readModuleData s!"project/{raw}.olean"
    ensure (d.constNames == d.constants.map (·.name)) s!"Bad name table {name}"
    for i in d.imports do
      ensure (!i.runtimeOnly) s!"Runtime-only import {i.module}"
      if previous.contains i.module then continue
      ensure (i.module == `Init || i.module == `Lean.Util.CollectAxioms ||
              i.module.getRoot == `Mathlib) s!"Unapproved or out-of-order import {i.module}"
      external := external.push i
    previous := previous.insert name
    modules := modules.push (name, d)
  let mut env ← importModules external {} (trustLevel := 0) (loadExts := false)
  ensure (env.header.moduleNames.all fun m => !previous.contains m) "Contaminated base"
  let mut safe := #[]
  let mut skipped := 0
  let mut repeats := 0
  let mut theorems := 0
  for (name, d) in modules do
    let mut fresh : Std.HashMap Name ConstantInfo := {}
    let mut submit := #[]
    let mut count := 0
    for ci in d.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        continue
      ensure (!ci.isAxiom) s!"Local axiom {ci.name}"
      if ci.isTheorem then count := count + 1
      let mut c := ci
      if let some old := env.checked.get.find? ci.name then
        -- Distinct modules may generate identical equation lemmas. Replay each proof.
        let .thmInfo v := ci | throw (IO.userError s!"Redefinition {ci.name}")
        ensure (old.isTheorem && old.type == ci.type && old.levelParams == ci.levelParams &&
                old.all == ci.all) s!"Conflict {ci.name}"
        let newName := Name.num `DuplicateProof repeats
        c := .thmInfo { v with name := newName, all := [newName] }
        repeats := repeats + 1
      ensure (!fresh.contains c.name) s!"Repeated declaration {c.name}"
      submit := submit.push c.name
      fresh := fresh.insert c.name c
    -- Preserve the checked kernel constants and clear per-file elaborator state.
    -- Different modules can legitimately use the same private short names.
    env ← (Environment.ofKernelEnv env.toKernelEnv).replay fresh
    for n in submit do
      ensure ((env.checked.get.find? n).isSome) s!"Not replayed {n}"
    safe := safe ++ submit
    theorems := theorems + count
    IO.println s!"Replayed {name} {submit.size} safe {count} theorems"
  IO.println s!"Totals {modules.size} modules, {safe.size} safe, {theorems} theorem entries, {skipped} runtime, {repeats} duplicates"
  closure env safe
  IO.println "PASS"
