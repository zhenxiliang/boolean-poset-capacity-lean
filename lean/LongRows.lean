import LongTiling
import SharpPacking

/-! Standard labels in a cube with a distinguishing last coordinate.
The suffix at the join of two half-rows may repeat. -/
namespace LongChains
open Finset BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {N M k : ℕ}

def flag (i : Fin (2*k)) := decide (k ≤ i.val)

structure Rows (N k M : ℕ) where
  z : Fin M → Fin (2*k) → Cube N
  mono : ∀ i, Monotone (z i)

namespace Rows
variable (R : Rows N k M)

def raw : Original k M → Bool × Cube N
  | .p => (false,univ)
  | .q => (true,univ)
  | .u => (false,∅)
  | .v => (true,∅)
  | .row i => (flag i.2,R.z i.1 i.2)
  | .stem i | .dot i => Fin.elim0 i

def label := FourChains.withBit ∘ R.raw

theorem raw_mono : Monotone R.raw := by
  have up (i j : Fin (2*k)) (h : i ≤ j) : flag i ≤ flag j := by
    apply Bool.le_iff_imp.mpr
    simp only [flag,decide_eq_true_eq]
    omega
  intro x y h
  change precedes _ _ at h
  change (R.raw x).1 ≤ (R.raw y).1 ∧ (R.raw x).2 ⊆ (R.raw y).2
  cases x <;> cases y <;> simp [precedes,raw] at h ⊢ <;>
    first | exact Fin.elim0 (by assumption) | simp [flag,h,not_le.mpr h] | skip
  all_goals first
    | exact ⟨up _ _ h.2,by rw [h.1]; exact R.mono _ h.2⟩
    | simp [flag,h]

theorem label_mono : Monotone R.label := fun _ _ le =>
  FourChains.bit_mono (R.raw_mono le).1 (R.raw_mono le).2

theorem inject (hn : 0 < N) (inside : ∀ i j, R.z i j ≠ ∅ ∧ R.z i j ≠ univ)
    (distinct : ∀ i j i' j', flag j = flag j' → R.z i j = R.z i' j' → i = i' ∧ j = j') :
    Function.Injective R.label := by
  have b : (univ : Cube N) ≠ ∅ := by
    intro e
    have t := congrArg Finset.card e
    simp at t
    omega
  have l (i j) := (inside i j).1
  have r (i j) := (inside i j).2
  apply FourChains.bit_injective.comp
  intro x y h
  cases x <;> cases y <;>
    simp [raw,b,Ne.symm b,l,r,fun i j => Ne.symm (l i j),fun i j => Ne.symm (r i j)] at h ⊢ <;>
      first
        | exact Fin.elim0 (by assumption)
        | exact Prod.ext (distinct _ _ _ _ h.1 h.2).1 (distinct _ _ _ _ h.1 h.2).2

end Rows

def Standard (N k M : ℕ) := ∃ R : Rows N k M, Function.Injective R.label

theorem Standard.admits (s : Standard N k M) : Admits (Original k M) (N+1) := by
  obtain ⟨R,hR⟩ := s
  exact ⟨R.label,hR,fun _ _ le => R.label_mono le⟩

theorem standard_zero (hn : 0 < N) (k : ℕ) : Standard N k 0 := by
  let R : Rows N k 0 := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  exact ⟨R,R.inject hn (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)⟩

/-- The row formulation is equivalent to prescribing exactly the four labels. -/
theorem standard_iff :
    Standard N k M ↔ ∃ f : Original k M → Cube (N+1), Weak f ∧
      f .p = FourChains.withBit (false,(univ : Cube N)) ∧
      f .q = FourChains.withBit (true,(univ : Cube N)) ∧
      f .u = FourChains.withBit (false,(∅ : Cube N)) ∧
      f .v = FourChains.withBit (true,(∅ : Cube N)) := by
  constructor
  · rintro ⟨R,hR⟩
    exact ⟨_,⟨hR,fun _ _ le => R.label_mono le⟩,rfl,rfl,rfl,rfl⟩
  rintro ⟨f,hf,p,q,u,v⟩
  let drop := fun X : Cube (N+1) => takeBits Fin.castSucc X
  have get (X : Cube (N+1)) (j : Fin N) : j ∈ drop X ↔ j.castSucc ∈ X := take_mem _ _ _
  let R : Rows N k M := {
    z := fun i j => drop (f (.row (i,j)))
    mono := fun i _ _ le => take_mono _ (hf.2 (show precedes (.row (i,_)) (.row (i,_))
      from ⟨rfl,le⟩))
  }
  have mark (i : RankCut.Row (2*k) M) :
      Fin.last N ∈ f (.row i) ↔ flag i.2 = true := by
    simp only [flag,decide_eq_true_eq]
    constructor
    · intro l
      by_contra! lt
      have z := hf.2 (show precedes (.row i) .p from lt) l
      rw [p] at z
      exact FourChains.last_out _ z
    · intro h
      apply hf.2 (show precedes .v (.row i) from h)
      rw [v]
      exact mem_insert_self _ _
  have e : R.label = f := by
    funext x
    cases x with
    | stem i | dot i => exact Fin.elim0 i
    | u => exact u.symm
    | v => exact v.symm
    | p => exact p.symm
    | q => exact q.symm
    | row i =>
      change FourChains.withBit (flag i.2,drop (f (.row i))) = _
      ext j
      cases j using Fin.lastCases with
      | last =>
        rw [mark]
        cases flag i.2 <;> simp [FourChains.withBit,FourChains.last_out]
      | cast j =>
        cases flag i.2 <;> simp [FourChains.withBit,Fin.castSucc_ne_last,get]
  exact ⟨R,e.symm ▸ hf.1⟩

#print axioms standard_iff
end
end LongChains
