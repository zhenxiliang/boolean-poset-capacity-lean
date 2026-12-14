import OrdDelta
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Pointwise convergence of the local rounding average

Away from a countable set of x, the local slope at floor(nx) is
irrational. Dirichlet approximation produces a fixed small nonzero
increment. Sum the quadratic inequalities over a moving block of
length floor(sqrt n). The two boundary errors then disappear.
-/
namespace OrdRanks.Average
open Finset Real Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

def badPoint (q : ℕ × ℤ) : ℝ := 1/(1+exp ((q.2 : ℝ)*log 2/q.1))
def exceptional := insert (0:ℝ) (Set.range badPoint)

theorem nonresonant {x : ℝ} (p : 0 < x) (u : x < 1) (good : x ∉ exceptional)
    {r : ℕ} (l : 0 < r) (z : ℤ) : (r : ℝ)*slopeAt x-z ≠ 0 := by
  intro e
  have a : log ((1-x)/x) = (z:ℝ)*log 2/r := by
    unfold slopeAt at e
    have c := log_pos (by norm_num : (1:ℝ)<2)
    field_simp at e ⊢
    linarith
  apply good
  refine Set.mem_insert_of_mem _ ⟨(r,z),?_⟩
  simp only [badPoint,←a,exp_log (div_pos (sub_pos.mpr u) p)]
  have h : 0 < 1+(1-x)/x := by have := div_pos (sub_pos.mpr u) p; linarith
  rw [div_eq_iff h.ne']
  field_simp

variable (neg : Bool) (β : ℝ)

def shifted (n j : ℕ) := (if neg then -phaseLog n j else phaseLog n j) + β

def moving (n j : ℕ) : ℝ :=
  (∑ i ∈ range n.sqrt, score (shifted neg β n (j+i))) / n.sqrt

theorem moving_bound (n j : ℕ) : |moving neg β n j| ≤ 1 := by
  by_cases e : n.sqrt = 0
  · simp [moving,e]
  have p := Nat.pos_of_ne_zero e
  rw [moving,abs_div,abs_of_nonneg (Nat.cast_nonneg n.sqrt : (0:ℝ) ≤ n.sqrt),div_le_iff₀ (by positivity),one_mul]
  exact sum_bound (fun _ => score_bound _) _

theorem local_limit {x : ℝ} (p : 0 < x) (u : x < 1) (good : x ∉ exceptional) :
    Tendsto (fun n => moving neg β n (atIndex x n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q,hq,small⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
      (show (0:ℝ) < min 1 (ε/10) by positivity))).exists
  obtain ⟨r,hr,_,he⟩ := exists_nat_abs_mul_sub_round_le (slopeAt x) hq
  let z := round ((r:ℝ)*slopeAt x)
  let d := (r:ℝ)*slopeAt x-z
  have hd : 0 < |d| := abs_pos.mpr (nonresonant p u good hr z)
  have b : |d| ≤ 1 := he.trans (small.le.trans (min_le_left _ _))
  have c : 5 * |d| < ε/2 := by
    have a : |d| < ε/10 := he.trans_lt (small.trans_le (min_le_right _ _))
    linarith
  have tail := (tendsto_natCast_atTop_atTop.comp sqrt_big).const_div_atTop (4*(r:ℝ))
  have pos : 0 < d^2 := sq_pos_of_ne_zero (abs_pos.mp hd)
  filter_upwards [uniform_diff p u r pos,sqrt_big.eventually (eventually_gt_atTop 0),
    tail.eventually_lt_const (show 0 < ε/2 * |d| by positivity)] with n near large edge
  change 0 < n.sqrt at large
  change 4*(r:ℝ) / n.sqrt < ε/2 * |d| at edge
  let F := fun i => phaseLog n (atIndex x n + i)
  have hyp (i : ℕ) (l : i < n.sqrt) : |F (r+i)-F i-z-d| ≤ d^2 := by
    rw [show F (r+i)-F i-z-d = F (r+i)-F i-r*slopeAt x by unfold d; ring]
    exact near i l
  have est :
      |∑ i ∈ range n.sqrt, score (shifted neg β n (atIndex x n+i))| * |d| ≤
        4*r + (n.sqrt:ℝ)*(5*d^2) := by
    cases neg
    · apply block b _ _ _ z
      intro i l
      simp only [shifted,Bool.false_eq_true,ite_false,add_sub_add_right_eq_sub]
      exact hyp i l
    have rev (i : ℕ) (l : i < n.sqrt) :
        |shifted true β n (atIndex x n+(r+i)) - shifted true β n (atIndex x n+i)
          - (-z : ℤ) - -d| ≤ (-d)^2 := by
      rw [show shifted true β n (atIndex x n+(r+i)) - shifted true β n (atIndex x n+i)
          - (-z : ℤ) - -d = -(F (r+i)-F i-z-d) by simp [shifted,F]; ring,abs_neg,neg_sq]
      exact hyp i l
    have ok := block (d := -d) (by rwa [abs_neg])
      (fun i => shifted true β n (atIndex x n+i)) n.sqrt r (-z) rev
    rwa [abs_neg,neg_sq] at ok
  rw [dist_eq,sub_zero,moving,abs_div,abs_of_pos (show 0 < (n.sqrt:ℝ) by positivity),
    div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ hd.le
  apply est.trans_lt
  rw [div_lt_iff₀ (by positivity)] at edge
  have h := mul_lt_mul_of_pos_right c (mul_pos hd (show 0 < (n.sqrt:ℝ) by positivity))
  have sq := congrArg (fun t : ℝ => (n.sqrt : ℝ)*t) (sq_abs d)
  dsimp at sq
  linarith

#print axioms local_limit
end
end OrdRanks.Average
