import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Integer estimates for the middle rank

The two square inequalities avoid analysis and apply in every dimension.
The threshold for the rank-cut argument starts at suffix dimension ten.
-/
namespace SymmetricChains
set_option maxHeartbeats 1200000

abbrev width (m : ℕ) := m.choose (m/2)

theorem width_succ (m : ℕ) : width (m+1) ≤ 2 * width m := by
  by_cases h : (m+1)/2 = 0
  · have : m = 0 := by omega
    subst m
    decide
  let k := (m+1)/2 - 1
  unfold width
  rw [show (m+1)/2 = k+1 by dsimp [k]; omega,Nat.choose_succ_succ']
  have := Nat.choose_le_middle k m
  have := Nat.choose_le_middle (k+1) m
  omega

theorem middle_room (m : ℕ) (hm : 10 ≤ m) :
    4 * (m.choose (m/2) + 2) ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    have := width_succ m
    unfold width at this
    rw [pow_succ]
    omega

theorem twice_odd (k : ℕ) : width (2*(k+1)) = 2 * width (2*k+1) := by
  have h := Nat.choose_symm (n := 2*k+1) (k := k) (by omega)
  rw [show 2*k+1-k=k+1 by omega] at h
  unfold width
  rw [show 2*(k+1)/2=k+1 by omega,show (2*k+1)/2=k by omega,
      show 2*(k+1)=2*k+1+1 by omega,Nat.choose_succ_succ',h]; ring

theorem odd_gap (k : ℕ) :
    (2*k+1) * (2 * width (2*k)) = (2*k+2) * width (2*k+1) := by
  have h := Nat.choose_mul_succ_eq (2*k) k
  rw [show 2*k+1-k=k+1 by omega] at h
  unfold width
  rw [show 2*k/2=k by omega,show (2*k+1)/2=k by omega]
  calc
    _ = (2*k).choose k * (2*k+1) * 2 := by ring
    _ = _ := by rw [h]; ring

theorem even_step (k : ℕ) :
    width (2*(k+1)) * (2*k+2) = 4 * width (2*k) * (2*k+1) := by
  rw [twice_odd,show 2 * width (2*k+1) * (2*k+2) =
    2 * ((2*k+2) * width (2*k+1)) by ring,← odd_gap]
  ring

theorem even_upper (k : ℕ) :
    width (2*k)^2 * (2*k+1) ≤ (2^(2*k))^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_right (c := (2*k+2)^2) _ (Nat.pow_pos (by omega))
    calc
      _ = (width (2*(k+1)) * (2*k+2))^2 * (2*k+3) := by ring
      _ = 16 * (width (2*k)^2 * (2*k+1)) * ((2*k+1)*(2*k+3)) := by
        rw [even_step]; ring
      _ ≤ 16 * (2^(2*k))^2 * (2*k+2)^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ ih) (by nlinarith)
      _ = _ := by rw [show 2*(k+1)=2*k+2 by omega,pow_add]; ring

theorem even_lower (k : ℕ) (hk : 1 ≤ k) :
    (2^(2*k))^2 ≤ width (2*k)^2 * (4*k) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    apply Nat.le_of_mul_le_mul_right (c := (2*k+2)^2) _ (Nat.pow_pos (by omega))
    calc
      _ = 16 * (2^(2*k))^2 * (2*k+2)^2 := by
        rw [show 2*(k+1)=2*k+2 by omega,pow_add]; ring
      _ ≤ 16 * (width (2*k)^2 * (4*k)) * (2*k+2)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
      _ = 16 * width (2*k)^2 * (4*k*(2*k+2)^2) := by ring
      _ ≤ 16 * width (2*k)^2 * ((2*k+1)^2 * (4*(k+1))) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ = (width (2*(k+1)) * (2*k+2))^2 * (4*(k+1)) := by rw [even_step]; ring
      _ = _ := by ring

theorem middle_sq (m : ℕ) : (m.choose (m/2))^2 * (m+1) ≤ (2^m)^2 := by
  let k := m/2
  have e : m = 2*k ∨ m = 2*k+1 := by dsimp [k]; omega
  change width m ^ 2 * (m+1) ≤ _
  rcases e with e|e
  · rw [e]; exact even_upper k
  · have h := even_upper (k+1)
    rw [twice_odd,show 2*(k+1)=m+1 by omega,pow_succ 2 m,← e] at h
    nlinarith [Nat.mul_le_mul_left (width m ^ 2) (show m+1 ≤ m+1+1 by omega)]

theorem middle_sq_lower (m : ℕ) : (2^m)^2 ≤ (m.choose (m/2))^2 * (2*(m+1)) := by
  let k := m/2
  have e : m = 2*k ∨ m = 2*k+1 := by dsimp [k]; omega
  change _ ≤ width m ^ 2 * (2*(m+1))
  rcases e with e|e
  · by_cases h : 1 ≤ k
    · rw [e]
      exact (even_lower k h).trans (Nat.mul_le_mul_left _ (by omega))
    · have : m=0 := by omega
      rw [this]
      decide
  · have h := even_lower (k+1) (by omega)
    rw [twice_odd,show 2*(k+1)=m+1 by omega,pow_succ 2 m,← e,
      show 4*(k+1)=2*(m+1) by omega] at h
    nlinarith

#print axioms middle_room
#print axioms odd_gap
#print axioms middle_sq
#print axioms middle_sq_lower
end SymmetricChains
