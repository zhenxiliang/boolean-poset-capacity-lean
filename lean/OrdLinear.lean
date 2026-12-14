import OrdGlobalMean

/-!
# Row-wise equidistribution and the linear term of Dₘ

An interval indicator is a difference of two translated ceiling errors.
This gives equidistribution directly, including the possible atoms at zero.
-/
namespace OrdRanks
open Finset Real Filter Asymptotics
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

namespace Average

theorem full_score (neg : Bool) (β : ℝ) :
    Tendsto (fun n : ℕ => (∑ i ∈ range (n+1), score (shifted neg β n i))/(n+1))
      atTop (𝓝 0) := by
  have z := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := ((score_limit neg β).mul (z.const_sub 1)).add (z.const_mul (score β))
  rw [zero_mul,mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have eq : shifted neg β n n = β := by simp [shifted,phaseLog]
  rw [sum_range_succ,eq,rowScore]
  field_simp

theorem cdf_identity (x b : ℝ) (l : 0 ≤ b) (u : b ≤ 1) :
    (if Int.fract x < b then (1:ℝ) else 0) = b+(score (-x)-score (-x+b))/2 := by
  have a := Int.fract_nonneg x
  have c := Int.fract_lt_one x
  unfold score roundCost
  rw [Int.ceil_neg,Int.cast_neg]
  split
  · rename_i e
    have eq : ⌈-x+b⌉ = -⌊x⌋+1 := by
      rw [Int.ceil_eq_iff,Int.cast_add,Int.cast_neg,Int.cast_one]
      unfold Int.fract at *
      constructor <;> linarith
    rw [eq,Int.cast_add,Int.cast_neg,Int.cast_one]
    ring
  rename_i e
  have eq : ⌈-x+b⌉ = -⌊x⌋ := by
    rw [Int.ceil_eq_iff,Int.cast_neg]
    unfold Int.fract at *
    constructor <;> linarith
  rw [eq,Int.cast_neg]
  ring

/-- Each initial half-open interval has the expected limiting frequency. -/
theorem equidistribution (b : ℝ) (l : 0 ≤ b) (u : b ≤ 1) :
    Tendsto (fun n : ℕ =>
      (((range (n+1)).filter (fun i => Int.fract (phaseLog n i) < b)).card : ℝ)/(n+1))
      atTop (𝓝 b) := by
  have h := (((full_score true 0).sub (full_score true b)).div_const 2).const_add b
  rw [sub_zero,zero_div,add_zero] at h
  apply h.congr'
  filter_upwards with n
  have eq : (((range (n+1)).filter (fun i => Int.fract (phaseLog n i) < b)).card : ℝ) =
      ∑ i ∈ range (n+1), (b + (score (shifted true 0 n i) - score (shifted true b n i))/2) := by
    rw [←sum_boole]
    apply sum_congr rfl
    intro i _
    simpa [shifted] using cdf_identity (phaseLog n i) b l u
  rw [eq,sum_add_distrib,← sum_div,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  field_simp
  ring

end Average

theorem mean_round : Tendsto (fun n : ℕ => rowRound n / n) atTop (𝓝 (1/2)) := by
  have h := ((Average.score_limit false 0).const_sub 1).div_const 2
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have e : roundCost (phaseLog n n) = 0 := by simp [phaseLog,roundCost]
  rw [rowRound,sum_range_succ,e,add_zero,Average.rowScore]
  simp only [Average.shifted,Bool.false_eq_true,ite_false,add_zero,Average.score,
    sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one]
  field_simp
  ring

def linearCoeff : ℝ := 1/2 + (1-log (2*π)/2)/log 2

/-- Appendix A, (A.1), with a little-o remainder. -/
theorem linear_term :
    (fun n : ℕ => (D (bin n):ℝ) -
      ((n:ℝ)^2/(2*log 2) - (n:ℝ)/2*(log n/log 2) + linearCoeff*n))
      =o[atTop] (fun n : ℕ => (n:ℝ)) := by
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    intro e; exact False.elim ((show (n:ℝ) ≠ 0 by positivity) e))]
  have h := ((mean_round.add (row_limit.div_const (log 2))).add extra_vanish).sub_const linearCoeff
  rw [add_zero,show 1/2+(1-log (2*π)/2)/log 2 = linearCoeff from rfl,sub_self] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [dimension_split,mainTerm]
  have z := log_pos (by norm_num : (1:ℝ)<2)
  field_simp
  ring

#print axioms Average.equidistribution
#print axioms mean_round
#print axioms linear_term
end
end OrdRanks
