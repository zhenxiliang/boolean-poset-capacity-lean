import LongFamily

/-!
# Balanced prefix maps for the long-chain family
GPT、甄喜亮、胡涵

Two fair bits choose the map. The first selects one of the two columns
for each half of a row. Both bits together select the singleton column.
-/
namespace LongChains
open Finset Blocks BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {a k M D : ℕ} {base : Bool}

def bits : Bool → Bool → Cube 2
  | false,false => ∅
  | false,true => {1}
  | true,false => {0}
  | true,true => univ

theorem bits_unique : ∀ b c d e, bits b c = bits d e → b = d ∧ c = e := by decide +kernel

def coords (a : ℕ) : Fin a ⊕ Fin 2 ≃ Fin (a+2) :=
  Fintype.equivOfCardEq (by simp)

def pair (c : Bool × Bool) : V a k M D base → Cube a × Cube 2
  | .stem i => (Iio i,∅)
  | .u => (univ,bits false false)
  | .v => (univ,bits false true)
  | .p => (univ,bits true false)
  | .q => (univ,bits true true)
  | .row i => (univ,bits c.1 (decide (k ≤ i.2.val)))
  | .dot _ => (univ,bits c.1 c.2)

def plan (c : Bool × Bool) (x : V a k M D base) : Cube (a+2) :=
  (BooleanExtensions.split (coords a)).symm (pair c x)

abbrev scheme (a k M D : ℕ) (base : Bool) := plan (a:=a) (k:=k) (M:=M) (D:=D) (base:=base)

theorem plan_mono (c : Bool × Bool) : Monotone (scheme a k M D base c) := by
  intro x y h
  change precedes _ _ at h
  apply (split_le (coords a) _ _).mpr
  simp only [scheme,plan,Equiv.apply_symm_apply]
  have mono (i j : Fin (2*k)) (h : i ≤ j) :
      bits c.1 (decide (k ≤ i.val)) ⊆ bits c.1 (decide (k ≤ j.val)) := by
    by_cases u : k ≤ i.val
    · simp [u,show k ≤ j.val by omega]
    by_cases v : k ≤ j.val
    · simp only [u,v,decide_true,decide_false]
      cases c.1 <;> decide
    · simp [u,v]
  cases x <;> cases y <;> simp [precedes,pair] at h ⊢
  all_goals first
    | exact Iio_subset_Iio h
    | exact mono _ _ h.2
    | simp [bits]
  · cases c.1 <;> simp [h]
  · cases c.1 <;> simp [not_le.mpr h]

theorem stem_ne_univ (i : Fin a) : Iio i ≠ univ := by
  intro hi
  have h := congrArg Finset.card hi
  simp [Fin.card_Iio] at h
  omega

theorem plan_key (a k M D : ℕ) (base : Bool) :
    OnSkeleton (outside a k M D base) (scheme a k M D base (false,false)) := by
  refine ⟨?_,fun _ _ _ _ h => plan_mono _ h⟩
  intro x y hx hy h
  have e : pair (false,false) x = pair (false,false) y :=
    (BooleanExtensions.split (coords a)).symm.injective h
  have ne (i : Fin a) : (univ : Cube a) ≠ Iio i := (stem_ne_univ i).symm
  cases x <;> cases y <;> simp [pair,stem_ne_univ,ne] at hx hy e ⊢
  all_goals first
    | exact Fin.ext (by simpa [Fin.card_Iio] using congrArg Finset.card e)
    | have := bits_unique _ _ _ _ e; simp at this

theorem plan_fixed (c : Bool × Bool) (x : V a k M D base)
    (hx : x ∉ outside a k M D base) : plan c x = plan (false,false) x := by
  cases x <;> simp [plan,pair] at *

def tailKey (v : Cube (a+2)) : Bool × Bool :=
  let z := (BooleanExtensions.split (coords a) v).2
  (decide (0 ∈ z), decide (1 ∈ z))

theorem tailKey_old (z : Cube a) (b c : Bool) :
    tailKey ((BooleanExtensions.split (coords a)).symm (z,bits b c)) = (b,c) := by
  simp only [tailKey,Equiv.apply_symm_apply]
  cases b <;> cases c <;> decide

@[simp] theorem tailKey_row (c : Bool × Bool) (i : RankCut.Row (2*k) M) :
    tailKey (scheme a k M D base c (.row i)) = (c.1,decide (k ≤ i.2.val)) :=
  tailKey_old _ _ _

@[simp] theorem tailKey_dot (c : Bool × Bool) (i : Fin D) :
    tailKey (scheme a k M D base c (.dot i)) = c :=
  tailKey_old _ _ _

#print axioms plan_mono
#print axioms plan_key
end
end LongChains
