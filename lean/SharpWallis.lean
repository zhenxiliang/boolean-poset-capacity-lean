import SharpMiddle
import Mathlib.Data.Real.Pi.Wallis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Middle-layer density from the Wallis product

Wallis' finite product is related exactly to the middle binomial
coefficient in even dimension. Rounding the dimension up to the next
even one leaves the density unchanged.
-/
namespace SymmetricChains
open Filter Real
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem wallis_identity (k : ℕ) :
    Wallis.W k * ((width (2*k) : ℝ)^2 * (2*(k:ℝ)+1)) = (2^(2*k):ℝ)^2 := by
  induction k with
  | zero => norm_num [Wallis.W,width]
  | succ k ih =>
    have step : (width (2*(k+1)) : ℝ) * (2*k+2) =
        4 * width (2*k) * (2*(k:ℝ)+1) := by
      exact_mod_cast even_step k
    rw [Wallis.W_succ,Nat.cast_succ,show 2*((k:ℝ)+1)+1=2*k+3 by ring]
    have e : (2^(2*(k+1)):ℝ)^2 = (2^(2*k):ℝ)^2 * 16 := by
      rw [Nat.mul_add,pow_add]
      ring
    rw [e,← ih]
    field_simp
    linear_combination
      (Wallis.W k * (2*(k:ℝ)+3) * (width (2*(k+1)) * (2*(k:ℝ)+2) +
        4 * width (2*k) * (2*(k:ℝ)+1))) * step

def ratio (n : ℕ) := (width n : ℝ)/2^n
def scaled (n : ℕ) := √((n:ℝ)+1) * ratio n

theorem even_ratio (k : ℕ) :
    (Wallis.W k)⁻¹ = (2*(k:ℝ)+1) * ratio (2*k)^2 := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [ratio,div_pow]
  have h := wallis_identity k
  field_simp
  linarith

theorem ratio_round (n : ℕ) : ratio n = ratio (2*((n+1)/2)) := by
  by_cases h : n % 2 = 0
  · rw [show 2*((n+1)/2)=n by omega]
  · let k := n/2
    have e : n = 2*k+1 := by dsimp [k]; omega
    rw [show (n+1)/2=k+1 by omega,ratio,ratio,twice_odd,← e,
      show 2*(k+1)=n+1 by omega,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
    ring

theorem scaled_bounds (n : ℕ) :
    (1 - 1/((n:ℝ)+1)) * (Wallis.W ((n+1)/2))⁻¹ ≤ scaled n ^ 2 ∧
    scaled n ^ 2 ≤ (Wallis.W ((n+1)/2))⁻¹ := by
  let k := (n+1)/2
  have lo : (n:ℝ)+1 ≤ 2*(k:ℝ)+1 := by exact_mod_cast (show n+1 ≤ 2*k+1 by dsimp [k]; omega)
  have hi : 2*(k:ℝ)+1 ≤ n+2 := by exact_mod_cast (show 2*k+1 ≤ n+2 by dsimp [k]; omega)
  rw [scaled,mul_pow,sq_sqrt (by positivity),even_ratio,← ratio_round,← mul_assoc]
  refine ⟨mul_le_mul_of_nonneg_right ?_ (sq_nonneg _),mul_le_mul_of_nonneg_right lo (sq_nonneg _)⟩
  change (1-1/((n:ℝ)+1)) * (2*(k:ℝ)+1) ≤ (n:ℝ)+1
  have hc : 0 < (n:ℝ)+1 := by positivity
  field_simp
  rw [div_le_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

theorem middle_limit : Tendsto scaled atTop (𝓝 (√(2/π))) := by
  have hk : Tendsto (fun n : ℕ => (n+1)/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨2*b,fun n hn => by omega⟩
  have t := (Wallis.tendsto_W_nhds_pi_div_two.comp hk).inv₀ pi_div_two_pos.ne'
  change Tendsto (fun n : ℕ => (Wallis.W ((n+1)/2))⁻¹) atTop (𝓝 ((π/2)⁻¹)) at t
  rw [inv_div] at t
  have l := (tendsto_one_div_add_atTop_nhds_zero_nat.const_sub 1).mul t
  rw [sub_zero,one_mul] at l
  have h := tendsto_of_tendsto_of_tendsto_of_le_of_le (f := fun n => scaled n ^ 2) l t
    (fun n => (scaled_bounds n).1) (fun n => (scaled_bounds n).2)
  exact h.sqrt.congr' (Eventually.of_forall fun n => sqrt_sq (by unfold scaled ratio; positivity))

#print axioms wallis_identity
#print axioms middle_limit
end
end SymmetricChains
