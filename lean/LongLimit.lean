import LongError

/-! The leading coefficient of the slack at both thresholds. -/
namespace LongChains
open Real SymmetricChains Filter
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 800000
variable {k N M : ℕ}

theorem scaled_one (N : ℕ) : scaled N ≤ 1 := by
  have z : (width N:ℝ)^2*((N:ℝ)+1) ≤ (2^N:ℝ)^2 := by exact_mod_cast middle_sq N
  have s : (scaled N)^2 ≤ 1 := by
    rw [scaled,ratio,mul_pow,div_pow,sq_sqrt (by positivity),←mul_div_assoc,
      div_le_iff₀ (by positivity),one_mul,mul_comm]
    exact z
  nlinarith only [s]

theorem within_one (small : k^2 ≤ N) : (k:ℝ)/√(N:ℝ) ≤ 1 := by
  have l : (k:ℝ) ≤ √(N:ℝ) :=
    (le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast small)
  exact div_le_one_of_le₀ l (by positivity)

theorem scaled_cap (hk : 2 ≤ k) (small : k^2 ≤ N) :
    scaledSlack N k (standardMax N k) ≤ 17 := by
  have pn : 0 < N := by nlinarith
  have le := standard_le_max pn (show 0 < k by omega)
  have q := (abs_le.mp (scaled_error hk small le_rfl (by omega))).2
  linarith only [q,scaled_one N,within_one small]

theorem slack_tiny (hk : 2 ≤ k) (tiny : (k:ℝ) / √(N:ℝ) ≤ 1/68) (hn : 0 < N) :
    2^N ≤ 2*(k*standardMax N k) + 2 := by
  have pos : 0 < (N:ℝ) := by exact_mod_cast hn
  have pd : 0 < ((k-1:ℕ):ℝ) := by exact_mod_cast (show 0 < k-1 by omega)
  have l := (div_le_iff₀ (by positivity)).mp tiny
  have q : (k:ℝ) ≤ √(N:ℝ) := by linarith [sqrt_nonneg (N:ℝ)]
  have b : k^2 ≤ N := by
    exact_mod_cast (le_sqrt (by positivity) (by positivity)).mp q
  have w := scaled_cap hk b
  rw [scaledSlack,div_le_iff₀ pd] at w
  have d : ((k-1:ℕ):ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
  have c : slack N k (standardMax N k) ≤ 1/4 := by
    apply le_of_mul_le_mul_right _ (show 0 < √((N:ℝ)+1) by positivity)
    linarith only [d,w,l,sqrt_le_sqrt (show (N:ℝ) ≤ (N:ℝ)+1 by linarith)]
  rw [slack,sub_le_comm,le_div_iff₀ (by positivity),pow_succ] at c
  have n : (8:ℝ) ≤ 2^N := by
    exact_mod_cast (show 2^3 ≤ 2^N from Nat.pow_le_pow_right (by decide) (by nlinarith))
  have v : (2:ℝ)^N ≤ 2*(k*(standardMax N k:ℝ)) + 2 := by nlinarith only [c,n]
  exact_mod_cast v

variable (K : ℕ → ℕ)
def Slow (K : ℕ → ℕ) : Prop :=
  (∀ᶠ N in atTop, 2 ≤ K N) ∧ Tendsto (fun N => (K N:ℝ)/√(N:ℝ)) atTop (𝓝 0)

theorem Slow.sq {K : ℕ → ℕ} (h : Slow K) : ∀ᶠ N in atTop, (K N)^2 ≤ N := by
  filter_upwards [h.2.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop 1]
    with N small hn
  have t : (K N:ℝ) ≤ √(N:ℝ) := by
    simpa using ((div_lt_iff₀ (by positivity)).mp small).le
  exact_mod_cast (le_sqrt (by positivity) (by positivity)).mp t

theorem asymptotic {K C : ℕ → ℕ} (h : Slow K)
    (range : ∀ᶠ N in atTop, standardMax N (K N) ≤ C N ∧ C N ≤ maxRows (N+1) (K N)+1) :
    Tendsto (fun N => scaledSlack N (K N) (C N)) atTop (𝓝 (√(2/π))) := by
  have b := h.2.const_mul 16
  rw [mul_zero] at b
  have low := middle_limit.sub b
  have high := middle_limit.add b
  rw [sub_zero] at low
  rw [add_zero] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [h.1,h.sq,range] with N hk sm hw
    exact sub_le_comm.mp (by linarith only [(abs_le.mp (scaled_error hk sm hw.1 hw.2)).1])
  · filter_upwards [h.1,h.sq,range] with N hk sm hw
    linarith only [(abs_le.mp (scaled_error hk sm hw.1 hw.2)).2]

theorem max_asymptotic {K : ℕ → ℕ} (h : Slow K) :
    Tendsto (fun N => scaledSlack N (K N) (maxRows (N+1) (K N))) atTop (𝓝 (√(2/π))) := by
  apply asymptotic h
  filter_upwards [h.1,eventually_ge_atTop 1] with N hk hn
  exact ⟨standard_le_max hn (by omega),by omega⟩

theorem forbidden_asymptotic {K : ℕ → ℕ} (h : Slow K) :
    Tendsto (fun N => scaledSlack N (K N) (maxRows (N+1) (K N)+1)) atTop (𝓝 (√(2/π))) := by
  apply asymptotic h
  filter_upwards [h.1,eventually_ge_atTop 1] with N hk hn
  exact ⟨(standard_le_max hn (show 0 < K N by omega)).trans (Nat.le_succ _),le_rfl⟩

theorem standard_asymptotic {K : ℕ → ℕ} (h : Slow K) :
    Tendsto (fun N => scaledSlack N (K N) (standardMax N (K N))) atTop (𝓝 (√(2/π))) := by
  apply asymptotic h
  filter_upwards [h.1,eventually_ge_atTop 1] with N hk hn
  exact ⟨le_rfl,(standard_le_max hn (show 0 < K N by omega)).trans (Nat.le_succ _)⟩

#print axioms max_asymptotic
#print axioms forbidden_asymptotic
#print axioms standard_asymptotic
end
end LongChains
