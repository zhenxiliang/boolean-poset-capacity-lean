import SharpLP
import SharpWallis

/-!
# Exact asymptotic loss and obstruction to smaller safety margins

The ambient square root times the relative slack converges to
sqrt(2/pi). Adding any fixed number of components preserves the limit.
Adding just one prevents the existence of an embedding.
-/
namespace FourChains
open Filter Real SymmetricChains BooleanExtensions Blocks
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

def slack (t n : ℕ) : ℝ :=
  ((2:ℝ)^n - Lambda (idx (M := maxChains n + t))) / 2^n

theorem sqrt_decay : Tendsto (fun n : ℕ => √(n:ℝ)/2^n) atTop (𝓝 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := 2) (by norm_num)
  simp only [pow_one] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have l : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_right (sqrt_le_left (by positivity) |>.mpr (by nlinarith))
      (by positivity)

theorem slack_bounds (N : ℕ) (hN : 10 ≤ N) :
    scaled N ≤ √((N+1:ℕ):ℝ)*slack 0 (N+1) ∧
    √((N+1:ℕ):ℝ)*slack 0 (N+1) ≤
      scaled N + 4 * (√((N+1:ℕ):ℝ)/2^(N+1)) + scaled N * (1/(N:ℝ)) := by
  obtain ⟨lo,hi⟩ := uniform_gap hN
  have l : 2*(maxChains (N+1):ℝ) + 2 + width N ≤ 2^N := by exact_mod_cast lo
  have h : (N:ℝ) * 2^N ≤ (N:ℝ)*(2*(maxChains (N+1):ℝ) + 4 + width N) + width N := by
    exact_mod_cast hi
  have pos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have step : 2^N ≤ 2*(maxChains (N+1):ℝ)+4+width N + width N / (N:ℝ) := by
    apply (sub_le_iff_le_add'.mp)
    apply (le_div_iff₀ pos).mpr
    linarith
  have a : ratio N ≤ slack 0 (N+1) ∧
      slack 0 (N+1) ≤ ratio N + 4/2^(N+1) + ratio N * (1/(N:ℝ)) := by
    rw [slack,lambda_exact,Nat.add_zero (maxChains (N+1)),pow_succ,ratio]
    constructor
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_right l (show (0:ℝ) ≤ 2^N by positivity)]
    · rw [show (width N:ℝ)/2^N + 4/(2^N*2) + width N/2^N*(1/(N:ℝ)) =
          (2*width N + 4 + 2*((width N:ℝ)/N))/(2^N*2) by ring]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
  rw [Nat.cast_add,Nat.cast_one,scaled]
  refine ⟨mul_le_mul_of_nonneg_left a.1 (by positivity),?_⟩
  apply (mul_le_mul_of_nonneg_left a.2 (show 0 ≤ √((N:ℝ)+1) by positivity)).trans
  exact le_of_eq (by ring)

theorem max_slack_limit :
    Tendsto (fun n : ℕ => √(n:ℝ)*slack 0 n) atTop (𝓝 (√(2/π))) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have err := (sqrt_decay.comp (tendsto_add_atTop_nat 1)).const_mul 4
  have upper := (middle_limit.add err).add (middle_limit.mul tendsto_one_div_atTop_nhds_zero_nat)
  rw [mul_zero,mul_zero,add_zero,add_zero] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' middle_limit upper
    ((eventually_ge_atTop 10).mono fun n hn => (slack_bounds n hn).1)
    ((eventually_ge_atTop 10).mono fun n hn => (slack_bounds n hn).2)

theorem slack_limit (t : ℕ) :
    Tendsto (fun n : ℕ => √(n:ℝ)*slack t n) atTop (𝓝 (√(2/π))) := by
  have h := max_slack_limit.sub (sqrt_decay.const_mul (4*(t:ℝ)))
  rw [mul_zero,sub_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  simp only [slack,lambda_exact,Nat.add_zero,Nat.cast_add]
  ring

/-- Any safety margin which is little-o of the reciprocal square root fails,
even on these four-element components and a four-element skeleton. -/
theorem smaller_margin_fails (ε : ℕ → ℝ)
    (small : Tendsto (fun n : ℕ => √(n:ℝ)*ε n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Lambda (idx (M := maxChains n + 1)) ≤ (2:ℝ)^n * (1-ε n) ∧
      ¬ Admits (V (maxChains n + 1)) n := by
  have p : (0:ℝ) < √(2/π) := by positivity
  obtain ⟨a,ha,hb⟩ := exists_between p
  filter_upwards [small.eventually (gt_mem_nhds ha),
    (slack_limit 1).eventually (lt_mem_nhds hb)] with n h k
  have l : √(n:ℝ)*ε n < √(n:ℝ)*slack 1 n := lt_trans h k
  have r : ε n ≤ slack 1 n := by
    by_contra! e
    exact (not_le_of_gt l) (mul_le_mul_of_nonneg_left e.le (sqrt_nonneg _))
  rw [slack,le_div_iff₀ (by positivity)] at r
  exact ⟨by linarith,exceeds n⟩

#print axioms slack_bounds
#print axioms max_slack_limit
#print axioms slack_limit
#print axioms smaller_margin_fails
end
end FourChains
