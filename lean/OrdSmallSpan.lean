import OrdTrim
import OrdCorollaries

/-!
# Short layered orders and the endpoint-cost simplifications in R2
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem unit_dim {a : Fin n → ℕ} (e : ∀ i, a i = 1) : D a = n-1 := by
  have p : ∀ i, 0 < a i := fun i => by rw [e]; decide
  have u := dim_lt_size (K a)
  rw [dim_K p,card_K] at u
  have s : ∑ i, a i = n := by simp [e]
  rw [s] at u
  apply le_antisymm u
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact D_lower p

theorem trim_singletons {a : Fin (n+2) → ℕ} (p : ∀ i, 0 < a i)
    (j : Fin (trimSize a)) (l : trimIndex a j = 0 ∨ trimIndex a j = Fin.last (n+1)) :
    trim a j = 1 := by
  let x : K a := ⟨trimIndex a j,⟨0,p _⟩⟩
  have z := (trim_range a x).mpr ⟨j,rfl⟩
  have hi : a (trimIndex a j) ≤ 1 := by
    by_contra! b
    rcases l with e|e
    · exact z.1 ⟨by rw [layer_card,← e]; exact b,layer_mem.mpr e⟩
    exact z.2 ⟨by rw [layer_card,← e]; exact b,layer_mem.mpr e⟩
  exact le_antisymm hi (p _)

theorem drop_cases (n : ℕ) : dropLayer n = 0 ∨ dropLayer n = 1 := by
  have := drop_le n
  omega

theorem span_two (a : Fin 2 → ℕ) (p : ∀ i, 0 < a i) :
    span (K a) = 1 + if 1 < a 0 ∧ 1 < a 1 then 1 else 0 := by
  have e (j : Fin (trimSize a)) : trim a j = 1 := by
    apply trim_singletons p
    simp only [Fin.ext_iff,Fin.val_zero,Fin.val_last]
    omega
  rw [span_K a p,unit_dim e,trimSize]
  change 2-dropLayer (a 0)-dropLayer (a 1)-1+dropLayer (a 0)+dropLayer (a 1) = _
  unfold dropLayer
  split_ifs <;> omega

theorem only_middle (a : Fin (n+3) → ℕ) (p : ∀ i, 0 < a i)
    (s : ∀ i, i ≠ 0 → i ≠ Fin.last (n+2) → a i = 1) :
    span (K a) = n+2 := by
  have e (j : Fin (trimSize a)) : trim a j = 1 := by
    by_cases l : trimIndex a j = 0 ∨ trimIndex a j = Fin.last (n+2)
    · exact trim_singletons p j l
    exact s _ (fun t => l (.inl t)) (fun t => l (.inr t))
  rw [span_K a p,unit_dim e,trimSize]
  have b := drop_le (a 0)
  have c := drop_le (a (Fin.last (n+1+1)))
  omega

def middleOnly (x i j : ℕ) := if i = j then x else 1

theorem run_middle (x L R : ℕ) (l : L = 0 ∨ L = 1) (r : R = 0 ∨ R = 1) :
    (run (middleOnly x (1-L)) (3-L-R)).1 = bits (x+(2-(L+R))) := by
  have a : bits x ≤ bits (x+1) := Nat.clog_mono_right _ (by omega)
  have b : bits (x+1) ≤ bits (x+2) := Nat.clog_mono_right _ (by omega)
  have c := clog_step (show x ≤ x+1 by omega)
  have d := clog_step (show x+1 ≤ x+2 by omega)
  change bits (x+1) + x ≤ bits x + (x+1) at c
  change bits (x+2) + (x+1) ≤ bits (x+1) + (x+2) at d
  rcases l with rfl|rfl <;> rcases r with rfl|rfl <;>
    simp [run,middleOnly,step] <;> omega

theorem span_three (a : Fin 3 → ℕ) (p : ∀ i, 0 < a i) :
    let f := dropLayer (a 0)+dropLayer (a 2)
    span (K a) = f + bits (a 1+(2-f)) := by
  let L := dropLayer (a 0)
  let R := dropLayer (a 2)
  let t := middleOnly (a 1) (1-L)
  have e : trim a = (fun i : Fin (trimSize a) => t i.val) := by
    ext i
    have b : L ≤ 1 := drop_le _
    have mid : trimIndex a i = 1 ↔ 1-L = i.val := by
      rw [Fin.ext_iff]
      change i.val+L = 1 ↔ _
      omega
    unfold t middleOnly
    split
    · rename_i z
      rw [trim,mid.mpr z]
    rename_i z
    have ne := mt mid.mp z
    apply trim_singletons p
    simp only [Fin.ext_iff,Fin.val_zero,Fin.val_last] at *
    change (trimIndex a i).val ≠ 1 at ne
    omega
  rw [span_K a p,e,D_run]
  change (run t (3-L-R)).1+L+R = L+R+bits (a 1+(2-(L+R)))
  unfold t
  rw [run_middle _ _ _ (drop_cases _) (drop_cases _)]
  unfold L R
  omega

#print axioms span_two
#print axioms span_three
end
end OrdRanks
