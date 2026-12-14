import TenCopies
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Elementary uniform entropy estimates with an explicit log(n+1) error. -/
open Real Finset Filter
open scoped Topology
noncomputable section
namespace Boxes
set_option maxHeartbeats 1300000
variable {n k i : ℕ}

def pm (n : ℕ) (p : ℝ) (i : ℕ) := p^i * (1-p)^(n-i) * n.choose i

theorem pm_eq (n : ℕ) (p : ℝ) : ∑ i ∈ range (n+1), pm n p i = 1 := by
  unfold pm
  rw [← add_pow]
  simp

theorem pm_step (n i : ℕ) (l : i < n) (p : ℝ) :
    pm n p (i+1) * ((1-p)*(i+1)) = pm n p i * (p*((n:ℝ)-i)) := by
  have c : (n.choose (i+1):ℝ)*((i:ℝ)+1) = n.choose i*((n:ℝ)-i) := by
    rw [← Nat.cast_sub l.le]
    exact_mod_cast Nat.choose_succ_right_eq n i
  have e : (1-p)^(n-i) = (1-p)^(n-(i+1))*(1-p) :=
    (congrArg (fun j : ℕ => (1-p)^j) (show n-i=n-(i+1)+1 by omega)).trans (pow_succ _ _)
  unfold pm
  rw [e,pow_succ p]
  linear_combination (p^i * p * (1-p)^(n-(i+1)) * (1-p)) * c

theorem pm_mode (lo : 0 < k) (hi : k < n) (hn : i ≤ n) :
    pm n ((k:ℝ)/n) i ≤ pm n ((k:ℝ)/n) k := by
  let p := (k:ℝ)/n
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have pp : 0 < p := by unfold p; positivity
  have q : 0 < 1-p := sub_pos.mpr ((div_lt_one np).mpr (by exact_mod_cast hi))
  have pn : p*n = k := div_mul_cancel₀ _ np.ne'
  have pos (j) : 0 ≤ pm n p j := by unfold pm; positivity
  have inc (j : ℕ) (e : j < k) : pm n p j ≤ pm n p (j+1) := by
    have h : (1-p)*(j+1) ≤ p*((n:ℝ)-j) := by
      have w : (j:ℝ)+1 ≤ k := by exact_mod_cast e
      linarith
    apply le_of_mul_le_mul_right _ (show 0 < (1-p)*(j+1:ℝ) by positivity)
    rw [pm_step _ _ (by omega)]
    exact mul_le_mul_of_nonneg_left h (pos j)
  have dec (j : ℕ) (e : k ≤ j) (jn : j < n) : pm n p (j+1) ≤ pm n p j := by
    have h : p*((n:ℝ)-j) ≤ (1-p)*(j+1) := by
      have w : (k:ℝ) ≤ j := by exact_mod_cast e
      linarith
    apply le_of_mul_le_mul_right _ (show 0 < (1-p)*(j+1:ℝ) by positivity)
    rw [pm_step _ _ jn]
    exact mul_le_mul_of_nonneg_left h (pos j)
  rcases le_total i k with e|e
  · have a (j : ℕ) (ij : i ≤ j) (jk : j ≤ k) : pm n p i ≤ pm n p j := by
      induction j, ij using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (ih (by omega)).trans (inc j (by omega))
    exact a k e le_rfl
  · induction i, e using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (dec j hj hn).trans (ih (by omega))

theorem entropy_bounds (lo : 0 < k) (hi : k < n) :
    (n:ℝ)*binEntropy ((k:ℝ)/n) - log ((n:ℝ)+1) ≤ log (n.choose k:ℝ) ∧
    log (n.choose k:ℝ) ≤ (n:ℝ)*binEntropy ((k:ℝ)/n) := by
  let p := (k:ℝ)/n
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have pp : 0 < p := by unfold p; positivity
  have q : 0 < 1-p := sub_pos.mpr ((div_lt_one np).mpr (by exact_mod_cast hi))
  have pn : p*n = k := div_mul_cancel₀ _ np.ne'
  have cp : (0:ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hi.le)
  have pos : 0 < pm n p k := by unfold pm;positivity
  have up : pm n p k ≤ 1 := by
    rw [← pm_eq n p]
    exact single_le_sum (fun j _ => by unfold pm;positivity) (mem_range.mpr (by omega))
  have down : 1 ≤ ((n:ℝ)+1)*pm n p k := by
    have h := sum_le_card_nsmul (range (n+1)) (pm n p) (pm n p k)
      (fun i hi' => pm_mode lo hi (Nat.le_of_lt_succ (mem_range.mp hi')))
    rw [pm_eq,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
    exact h
  have eq : log (pm n p k) = log (n.choose k:ℝ) - (n:ℝ)*binEntropy p := by
    rw [pm,log_mul (by positivity) cp.ne',log_mul (by positivity) (by positivity),
      log_pow,log_pow,Nat.cast_sub hi.le,binEntropy,log_inv,log_inv]
    linear_combination -log p * pn + log (1-p) * pn
  have a := log_nonneg down
  rw [log_mul (by positivity) pos.ne',eq] at a
  have b := log_le_log pos up
  rw [eq,log_one] at b
  change (n:ℝ)*binEntropy p - _ ≤ _ ∧ _ ≤ (n:ℝ)*binEntropy p
  constructor <;> linarith

theorem partial_bounds (lo : 0 < k) (l : k ≤ n/2) :
    (n:ℝ)*binEntropy ((k:ℝ)/n) - log ((n:ℝ)+1) ≤ log (tail n (k+1):ℝ) ∧
    log (tail n (k+1):ℝ) ≤ (n:ℝ)*binEntropy ((k:ℝ)/n) + log ((n:ℝ)+1) := by
  have b := entropy_bounds lo (by omega : k < n)
  have p : (0:ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have inc : (n.choose k : ℝ) ≤ tail n (k+1) := by
    exact_mod_cast (single_le_sum (f:=n.choose) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self k)))
  have top : (tail n (k+1):ℝ) ≤ ((n:ℝ)+1)*n.choose k := by
    have q := sum_le_card_nsmul (range (k+1)) n.choose (n.choose k)
      (fun j h => Route.choose_left (Nat.le_of_lt_succ (mem_range.mp h)) l)
    rw [card_range,smul_eq_mul] at q
    unfold tail
    exact_mod_cast q.trans (Nat.mul_le_mul_right _ (by omega : k+1 ≤ n+1))
  have z := log_le_log (p.trans_le inc) top
  rw [log_mul (by positivity) p.ne'] at z
  exact ⟨b.1.trans (log_le_log p inc),by linarith [b.2]⟩

end Boxes
