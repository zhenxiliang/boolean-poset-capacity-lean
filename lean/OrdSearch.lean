import OrdCompress
import Mathlib.Tactic.Ring

/-!
# Combinatorial size of the compressed search

The rectangular table stores (C₀,e) with e=C₁-C₀. The bounds count
trial transitions, not individual machine instructions.
-/
namespace OrdRanks
open Finset
variable {m j k a : ℕ}

def options (j : ℕ) : Finset ℕ := {2^(j+1), 2^(j+1)-1, 2^j+1}
def candidates (m : ℕ) := insert 1 ((range m).biUnion options)

theorem candidate_mem : a ∈ candidates m ↔ Candidate m a := by
  simp only [candidates,mem_insert,mem_biUnion,mem_range,options,mem_singleton,Candidate]
  apply or_congr_right
  constructor
  · rintro ⟨j,p,z⟩
    exact ⟨j+1,by omega,p,z⟩
  rintro ⟨_|j,p,u,z⟩
  · omega
  exact ⟨j,u,z⟩

theorem options_bound (j : ℕ) : (options j).card ≤ 3 := by
  unfold options
  apply le_trans (card_insert_le _ _)
  apply Nat.add_le_add_right
  apply le_trans (card_insert_le _ _)
  simp

theorem candidates_bound (m : ℕ) : (candidates m).card ≤ 3*m+1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_biUnion_le.trans ?_) _)
  simpa [Nat.mul_comm] using sum_le_sum (s := range m) (fun i _ => options_bound i)

def encodeState (x : State) : State := (x.1,x.2-x.1)
def states (m : ℕ) : Finset State := range ((m+1)^2+1) ×ˢ range 2

theorem run_mem {f : ℕ → ℕ} (p : k ≤ m+1) (u : ∀ i < k, f i ≤ 2^m) :
    encodeState (run f k) ∈ states m := by
  have r := (state_bound f k u).trans (Nat.mul_le_mul_right (m+1) p)
  have e := (run_ok f k).2
  simp only [states,encodeState,mem_product,mem_range,sq]
  omega

theorem state_count (m : ℕ) : (states m).card = 2*((m+1)^2+1) := by
  simp [states,card_product,Nat.mul_comm]

def trials (m : ℕ) := range (m+1) ×ˢ (states m ×ˢ candidates m)

theorem trials_bound (m : ℕ) : (trials m).card ≤ 12*(m+1)^4 := by
  rw [trials,card_product,card_product,card_range,state_count]
  calc
    _ ≤ (m+1)*(4*(m+1)^2*(3*(m+1))) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul
      · have : 0 < (m+1)^2 := Nat.pow_pos (Nat.succ_pos _)
        omega
      have := candidates_bound m
      omega
    _ = _ := by ring

theorem rows_bound (m : ℕ) : 2*(states m).card ≤ 8*(m+1)^2 := by
  rw [state_count]
  have : 0 < (m+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  omega

#print axioms candidate_mem
#print axioms run_mem
#print axioms trials_bound
#print axioms rows_bound
end OrdRanks
