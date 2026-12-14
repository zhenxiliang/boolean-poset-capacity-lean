import OrdDP

/-!
# The four transitions and the compressed list of layer sizes
-/
namespace OrdRanks
open Finset BooleanExtensions
variable {a d n t e m : ℕ}

theorem bits_pow (d : ℕ) : bits (2^d) = d := Nat.clog_pow _ _ (by decide)

theorem bits_le : bits a ≤ d ↔ a ≤ 2^d := (Nat.le_pow_iff_clog_le (by decide)).symm

theorem bits_gt : d < bits a ↔ 2^d < a := by
  rw [← not_le,← not_le (a := a),bits_le]

theorem bits_eq (l : 2^d < a) (u : a ≤ 2^(d+1)) : bits a = d+1 := by
  have := bits_gt.mpr l
  have := bits_le.mpr u
  omega

theorem bits_flat (l : a ≤ n) (u : n ≤ 2^bits a) : bits n = bits a :=
  le_antisymm (bits_le.mpr u) (Nat.clog_mono_right _ l)

theorem bits_succ (d : ℕ) : bits (2^d+1) = d+1 := by
  apply bits_eq (by omega)
  rw [pow_succ]
  have p : 0 < 2^d := Nat.pow_pos (by decide)
  omega

theorem bits_plus_two (p : 0 < d) : bits (2^d+2) = d+1 := by
  apply bits_eq (by omega)
  rw [pow_succ]
  have h : 2^1 ≤ 2^d := Nat.pow_le_pow_right (by decide) p
  omega

@[simp] theorem bits_one : bits 1 = 0 := Nat.clog_of_right_le_one le_rfl _
@[simp] theorem bits_two : bits 2 = 1 := bits_pow 1
@[simp] theorem bits_three : bits 3 = 2 := bits_succ 1

/-- The state is (C₀,C₁). The following equality is (5) for e=C₁-C₀. -/
theorem step_formula (t e a : ℕ) :
    step (t,t+e) a = (t + min (e+bits a) (bits (a+1)),
      t + min (e+bits (a+1)) (bits (a+2))) := by
  simp only [step]
  congr 1 <;> omega

theorem step_unit (p : e ≤ 1) :
    step (t,t+e) 1 = (t+e,t+e+1) := by
  rw [step_formula,bits_one,bits_two,bits_three]
  congr 1 <;> omega

theorem step_power (p : e ≤ 1) (q : 0 < d) :
    step (t,t+e) (2^d) = (t+d+e,t+d+1) := by
  rw [step_formula,bits_pow,bits_succ,bits_plus_two q]
  congr 1 <;> omega

theorem step_almost (p : e ≤ 1) (eq : a+1 = 2^bits a) :
    step (t,t+e) a = (t+bits a,t+bits a+e) := by
  have eq' : a+2 = 2^bits a+1 := by omega
  rw [step_formula,eq',eq,bits_pow,bits_succ]
  congr 1 <;> omega

theorem step_inside (p : e ≤ 1) (l : a+2 ≤ 2^bits a) :
    step (t,t+e) a = (t+bits a,t+bits a) := by
  rw [step_formula,bits_flat (show a ≤ a+1 by omega) (by omega),
    bits_flat (show a ≤ a+2 by omega) l]
  congr 1 <;> omega

theorem step_ok (x : ℕ) {s : State} (l : s.1 ≤ s.2) (u : s.2 ≤ s.1+1) :
    (step s x).1 ≤ (step s x).2 ∧ (step s x).2 ≤ (step s x).1+1 := by
  have l₁ : bits x ≤ bits (x+1) := Nat.clog_mono_right _ (by omega)
  have l₂ : bits (x+1) ≤ bits (x+2) := Nat.clog_mono_right _ (by omega)
  have u₁ := clog_step (show x ≤ x+1 by omega)
  have u₂ := clog_step (show x+1 ≤ x+2 by omega)
  simp only [step,bits] at *
  omega

theorem run_ok (a : ℕ → ℕ) (k : ℕ) :
    (run a k).1 ≤ (run a k).2 ∧ (run a k).2 ≤ (run a k).1+1 := by
  induction k with
  | zero => simp [run]
  | succ k ih => exact step_ok _ ih.1 ih.2

theorem run_state (a : ℕ → ℕ) (k : ℕ) :
    ∃ t e : ℕ, e ≤ 1 ∧ run a k = (t,t+e) := by
  obtain ⟨l,u⟩ := run_ok a k
  exact ⟨(run a k).1,(run a k).2 - (run a k).1,by omega,Prod.ext rfl (by dsimp; omega)⟩

def Candidate (m a : ℕ) := a = 1 ∨ ∃ d : ℕ, 1 ≤ d ∧ d ≤ m ∧
    (a = 2^d ∨ a = 2^d-1 ∨ a = 2^(d-1)+1)

theorem compress_layer (p : 0 < a) (u : a ≤ 2^m) :
    ∃ b : ℕ, 0 < b ∧ b ≤ a ∧ Candidate m b ∧ ∀ s, step s b = step s a := by
  by_cases h : a = 1
  · exact ⟨a,p,le_rfl,.inl h,fun _ => rfl⟩
  have pos : 0 < bits a := Nat.clog_pos (by decide) (by omega)
  have le := bits_le.mpr u
  have l : a ≤ 2^bits a := Nat.le_pow_clog (by decide) a
  by_cases e : a = 2^bits a
  · exact ⟨a,p,le_rfl,.inr ⟨_,pos,le,.inl e⟩,fun _ => rfl⟩
  by_cases v : a+1 = 2^bits a
  · exact ⟨a,p,le_rfl,.inr ⟨_,pos,le,.inr (.inl (by omega))⟩,fun _ => rfl⟩
  let b := 2^(bits a-1)+1
  have lc : b ≤ a := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega)
  have eq : bits b = bits a := (bits_succ _).trans (Nat.sub_add_cancel pos)
  refine ⟨b,Nat.succ_pos _,lc,.inr ⟨_,pos,le,.inr (.inr rfl)⟩,?_⟩
  intro s
  have same (k : ℕ) (j : k ≤ 2) : bits (b+k) = bits (a+k) := by
    rw [bits_flat (show b ≤ b+k by omega) (by rw [eq]; omega),
      bits_flat (show a ≤ a+k by omega) (by omega),eq]
  rw [step,step,eq,same _ (by decide),same _ (by decide)]

#print axioms step_formula
#print axioms run_ok
#print axioms compress_layer
end OrdRanks
