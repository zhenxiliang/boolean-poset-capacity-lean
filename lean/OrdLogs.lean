import OrdAmplify
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The logarithmic sum through the linear term

Taking a difference between rows avoids numerical quadrature. The
Stirling correction occurs once per row, so its Cesàro mean suffices.
-/
namespace OrdRanks
open Finset Real Filter Stirling
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

def logFact (n : ℕ) : ℝ := log (n.factorial : ℝ)
def logRow (n : ℕ) : ℝ := ∑ j ∈ range (n+1), log (n.choose j : ℝ)
def correction (n : ℕ) : ℝ := logFact n - (n+1/2 : ℝ)*log n + n

theorem log_choose {n j : ℕ} (h : j ≤ n) :
    log (n.choose j : ℝ) = logFact n - logFact j - logFact (n-j) := by
  have eq : (n.choose j : ℝ) * j.factorial * (n-j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have pos := Nat.choose_pos h
  unfold logFact
  rw [←eq,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  ring

theorem log_fact_next (n : ℕ) :
    logFact (n+1) = log ((n : ℝ)+1) + logFact n := by
  unfold logFact
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    log_mul (by positivity) (by positivity)]

theorem row_factorials (n : ℕ) : logRow n =
    ((n : ℝ)+1)*logFact n - 2*∑ j ∈ range (n+1), logFact j := by
  have e : logRow n = ∑ j ∈ range (n+1), (logFact n - logFact j - logFact (n+1-1-j)) := by
    apply sum_congr rfl
    intro j hj
    rw [Nat.add_sub_cancel,log_choose (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [e,sum_sub_distrib,sum_sub_distrib,sum_range_reflect,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  ring

theorem row_next (n : ℕ) : logRow (n+1) - logRow n =
    ((n : ℝ)+1)*log (n+1 : ℝ) - logFact (n+1) := by
  rw [row_factorials,row_factorials,sum_range_succ _ (n+1),log_fact_next,
    Nat.cast_add,Nat.cast_one]
  ring

theorem exact_row (n : ℕ) :
    logRow n = (n : ℝ)*(n+1)/2 - logFact n/2 - ∑ i ∈ range n, correction (i+1) := by
  induction n with
  | zero => simp [logRow,logFact]
  | succ n ih =>
    have eq := row_next n
    rw [ih,log_fact_next] at eq
    rw [sum_range_succ,correction,log_fact_next]
    push_cast
    linarith

theorem correction_limit : Tendsto correction atTop (𝓝 (log (2*π)/2)) := by
  have z := (tendsto_stirlingSeq_sqrt_pi.log (by positivity)).add_const (log 2/2)
  rw [log_sqrt pi_pos.le] at z
  rw [log_mul (by norm_num) pi_pos.ne',show (log 2+log π)/2=log π/2+log 2/2 by ring]
  apply z.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  unfold correction logFact
  rw [log_stirlingSeq_formula,log_div (by positivity) (by positivity),
    log_exp,log_mul (by norm_num) (by positivity)]
  ring

def mainTerm (n : ℕ) : ℝ := (n : ℝ)^2/2 - (n : ℝ)/2 * log n

/-- The coefficient before division by log 2 and before rounding. -/
theorem row_limit : Tendsto (fun n : ℕ => (logRow n - mainTerm n) / n)
    atTop (𝓝 (1-log (2*π)/2)) := by
  have r := ((tendsto_add_atTop_iff_nat 1).mpr correction_limit).cesaro
  have c := correction_limit.div_atTop tendsto_natCast_atTop_atTop
  have l : Tendsto (fun n : ℕ => log (n : ℝ) / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h := ((r.const_sub 1).sub (c.div_const 2)).sub (l.div_const 4)
  rw [zero_div,zero_div,sub_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [exact_row,mainTerm,correction]
  field_simp
  ring

#print axioms row_limit
end
end OrdRanks
