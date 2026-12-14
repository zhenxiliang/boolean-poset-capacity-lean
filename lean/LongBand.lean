import RankCut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Central ranks and a two-sided exponential tail
GPT、甄喜亮、胡涵

The moment generating function is evaluated by the binomial theorem,
and the two one-sided tests are added before summing over the ranks.
-/
namespace LongChains
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {N d : ℕ}

def start (N d : ℕ) := (N+1-d)/2
def ranks (N d : ℕ) := Ico (start N d) (start N d+d)
def middle (N d : ℕ) := RankCut.band N (start N d) (start N d+d)
def tails (N d : ℕ) := 2^N - middle N d

theorem ranks_le (fit : d ≤ N+1) : start N d+d ≤ N+1 := by
  unfold start
  omega

theorem ranks_sub (fit : d ≤ N+1) : ranks N d ⊆ range (N+1) := by
  intro j hj
  exact mem_range.mpr ((mem_Ico.mp hj).2.trans_le (ranks_le fit))

theorem middle_le (fit : d ≤ N+1) : middle N d ≤ 2^N := by
  have p := sum_le_sum_of_subset_of_nonneg (f:=N.choose) (ranks_sub fit)
    (fun _ _ _ => Nat.zero_le _)
  rw [Nat.sum_range_choose] at p
  exact p

theorem tail_sum (fit : d ≤ N+1) :
    ∑ j ∈ range (N+1) \ ranks N d, N.choose j = tails N d := by
  have e := sum_sdiff (f:=N.choose) (ranks_sub fit)
  rw [Nat.sum_range_choose] at e
  change _ + middle N d = 2^N at e
  unfold tails
  omega

theorem outside_ranks {j : ℕ} (hj : j ∉ ranks N d) :
    2*j+d ≤ N ∨ N+d ≤ 2*j := by
  simp only [ranks,start,mem_Ico] at hj
  omega

theorem moment (N : ℕ) (z : ℝ) :
    ∑ j ∈ range (N+1), (N.choose j : ℝ) * exp ((2*(j:ℝ)-N) * z)
      ≤ 2^N * exp (N * (z^2/2)) := by
  calc
    _ = (exp z + exp (-z))^N := by
      rw [add_pow]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ N := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [←exp_nat_mul,←exp_nat_mul,←exp_add,Nat.cast_sub hj',mul_comm]
      congr 2
      ring
    _ = 2^N * (cosh z)^N := by rw [←mul_pow,cosh_eq]; ring
    _ ≤ _ := by
      rw [exp_nat_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _) (by positivity)

theorem tail_test (fit : d ≤ N+1) (z : ℝ) (hz : 0 ≤ z) :
    (tails N d : ℝ) * exp (d*z) ≤ 2 * (2^N * exp (N * (z^2/2))) := by
  let F (z : ℝ) (j : ℕ) := (N.choose j : ℝ) * exp ((2*(j:ℝ)-N)*z)
  have one (j : ℕ) (hj : j ∈ range (N+1) \ ranks N d) :
      (N.choose j : ℝ)*exp (d*z) ≤ F z j + F (-z) j := by
    have e : 2*(j:ℝ)+d ≤ N ∨ (N:ℝ)+d ≤ 2*j := by
      exact_mod_cast outside_ranks (mem_sdiff.mp hj).2
    unfold F
    rcases e with e | e
    · apply le_add_of_nonneg_of_le (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_le_exp,mul_neg,←neg_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hz
    · apply le_add_of_le_of_nonneg _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_le_exp]
      exact mul_le_mul_of_nonneg_right (by linarith) hz
  rw [←tail_sum fit,Nat.cast_sum,sum_mul]
  apply le_trans (sum_le_sum one)
  apply le_trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by unfold F; positivity))
  rw [sum_add_distrib,two_mul]
  have neg := moment N (-z)
  rw [neg_sq] at neg
  exact add_le_add (moment N z) neg

/-- Exact exponential estimate for the complement of d middle ranks. -/
theorem tail_bound (hn : 0 < N) (fit : d ≤ N+1) :
    (tails N d : ℝ) ≤ 2^N * (2 * exp (-((d:ℝ)^2/(2*N)))) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  let z := (d:ℝ)/N
  have e : (N:ℝ)*(z^2/2) = -((d:ℝ)^2/(2*N)) + d*z := by
    unfold z
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (exp_pos ((d:ℝ)*z))
  have b := tail_test fit z (by unfold z; positivity)
  rw [e,exp_add] at b
  exact b.trans (le_of_eq (by ring))

#print axioms tail_bound
end
end LongChains
