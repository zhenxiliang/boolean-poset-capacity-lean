import LongCriticalLimit

/-! Maximizing over skeletons of sublinear size does not change the
critical-window limit. -/
namespace LongChains.Critical
open Real Filter Finset SymmetricChains BooleanExtensions Blocks
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 900000
variable {K C : ℕ → ℕ} {c : ℝ} {N n t k M B : ℕ}

theorem density_room (dim : N = n+t) (pk : 0 < k)
    (a : density c/2 < fill n k (standardMax n k))
    (b : fill N k M < 2*density c) :
    M ≤ 2^(t+2) * standardMax n k := by
  have low := (lt_div_iff₀ (by positivity)).mp a
  have high := (div_lt_iff₀ (by positivity)).mp b
  rw [dim,pow_add] at high
  have cmp : (k:ℝ)*M ≤ k*(2^(t+2)*(standardMax n k:ℝ)) := by
    rw [pow_add]
    nlinarith only [high,mul_lt_mul_of_pos_right low (show (0:ℝ)<2^t by positivity)]
  have v : k*M ≤ k*(2^(t+2)*standardMax n k) := by exact_mod_cast cmp
  exact Nat.le_of_mul_le_mul_left v pk

theorem strongest_finite (dim : N = n+t) (hn : 0 < n) (fit : B ≤ standardMax n k)
    (hi : standardMax n k ≤ M) :
    fill N k M ≤ strongest k M B / 2^(N+1) ∧
    strongest k M B / 2^(N+1) ≤ fill N k M + 1/2^t := by
  obtain ⟨A,I,inst,idx,len,_,eq⟩ := (strongest_spec k M B).1
  obtain ⟨lo,up⟩ := alternate_skeleton idx hn (len.trans fit) hi
  rw [eq,fill,pow_succ]
  have weak : Lambda idx ≤ 2^(n+1) + 2*k*M := by
    nlinarith only [up,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k)
      (Nat.cast_nonneg (α:=ℝ) (standardMax n k))]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have b : 2*(k:ℝ)*M ≤ Lambda idx := by linarith
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right b (by positivity))
  · apply le_trans (div_le_div_of_nonneg_right weak (by positivity))
    rw [dim,pow_add,pow_succ]
    exact le_of_eq (by field_simp; ring)

theorem shift_bounds (discrete : DiscreteClaim) (pc : 0 < c) (kc : Window K c)
    (budget : SublinearBudget K C) (t : ℕ) :
    ∀ᶠ N in atTop, let k := K N
                   let M := forbidden N k
                   fill N k M ≤ strongest k M (C N) / 2^(N+1) ∧
                   strongest k M (C N) / 2^(N+1) ≤ fill N k M + 1/2^t := by
  have d := density_pos pc
  have small := (show Tendsto _ _ _ from budget).eventually_lt_const
    (show (0:ℝ) < 1/2^(t+2) by positivity)
  have a := ((standard_fill discrete pc (kc.add t)).comp (tendsto_sub_atTop_nat t)).eventually
    (lt_mem_nhds (show density c/2 < density c by linarith))
  have b := (forbidden_fill discrete pc kc).eventually_lt_const
    (show density c < 2*density c by linarith)
  filter_upwards [small,a,b,eventually_ge_atTop (t+1),eventually_pos pc kc]
    with N low left right hn pk
  have dim : N = N-t+t := by omega
  simp only [Function.comp_apply,←dim] at left
  have v := density_room dim pk left right
  have pos : 0 < forbidden N (K N) := Nat.succ_pos _
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at low
  have cmp : C N * 2^(t+2) < forbidden N (K N) := by exact_mod_cast low
  rw [mul_comm] at cmp
  exact strongest_finite dim (by omega)
    (Nat.le_of_mul_le_mul_left (cmp.le.trans v) (by positivity))
    (shorter_max (by omega) pk (by omega))

theorem strongest_critical (discrete : DiscreteClaim) (pc : 0 < c) (kc : Window K c)
    (budget : SublinearBudget K C) :
    Tendsto (fun N => 1 - strongest (K N) (forbidden N (K N)) (C N) / 2^(N+1)) atTop
      (𝓝 (1-√(2/π)*c*F c)) := by
  change Tendsto _ _ (𝓝 (1-density c))
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have e := (tendsto_const_nhds.div_atTop (a:=(1:ℝ))
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).eventually_lt_const
    (show 0 < ε/2 by linarith)
  obtain ⟨t,ht⟩ := e.exists
  have co := Metric.tendsto_nhds.mp (forbidden_fill discrete pc kc) (ε/2) (by positivity)
  filter_upwards [shift_bounds discrete pc kc budget t,co] with N bounds close
  rw [Real.dist_eq,abs_lt] at close ⊢
  constructor <;> linarith only [bounds.1,bounds.2,close.1,close.2,ht,pos]

#print axioms strongest_critical
end
end LongChains.Critical
