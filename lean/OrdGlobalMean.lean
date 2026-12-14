import OrdLocalMean
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# From moving block means to row means

The functions are constant on the n equal subintervals of [0,1).
Dominated convergence averages the local estimate. Shifting a row by
at most floor(sqrt n) then changes its mean by a vanishing amount.
-/
namespace OrdRanks.Average
open Finset Real Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1100000

def cell (n i : ℕ) := Set.Ico ((i:ℝ)/n) (((i:ℝ)+1)/n)
def stair (n : ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ range n, (cell n i).indicator (fun _ => f i) x

theorem stair_val {n : ℕ} (p : 0 < n) (f : ℕ → ℝ) {x : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) :
    stair n f x = f (atIndex x n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast p
  have mem (i : ℕ) : x ∈ cell n i ↔ atIndex x n = i := by
    rw [cell,Set.mem_Ico,atIndex,Nat.floor_eq_iff (by positivity),
        div_le_iff₀ hn,lt_div_iff₀ hn,mul_comm x]
  have lt : atIndex x n < n := by
    rw [atIndex,Nat.floor_lt (by positivity)]
    exact mul_lt_of_lt_one_right hn x1
  rw [stair,sum_eq_single (atIndex x n)]
  · exact Set.indicator_of_mem ((mem _).mpr rfl) _
  · intro i hi ne
    exact Set.indicator_of_not_mem (fun h => ne ((mem i).mp h).symm) _
  exact fun h => (h (mem_range.mpr lt)).elim

theorem stair_integral (n : ℕ) (f : ℕ → ℝ) :
    ∫ x in Set.Ico (0:ℝ) 1, stair n f x = (∑ i ∈ range n, f i) / n := by
  have hm (i : ℕ) : MeasurableSet (cell n i) := measurableSet_Ico
  have int (i : ℕ) : Integrable ((cell n i).indicator (fun _ => f i)) MeasureTheory.volume := by
    rw [integrable_indicator_iff (hm i),integrableOn_const]
    exact Or.inr (by rw [cell,volume_Ico]; simp)
  unfold stair
  rw [integral_finset_sum _ (fun i _ => (int i).integrableOn),sum_div]
  apply sum_congr rfl
  intro i hi
  have lt : i < n := mem_range.mp hi
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt lt
  have le : cell n i ⊆ Set.Ico (0:ℝ) 1 := by
    apply Set.Ico_subset_Ico (by positivity)
    rw [div_le_iff₀ hn,one_mul]
    exact_mod_cast lt
  rw [setIntegral_indicator (hm i),Set.inter_eq_self_of_subset_right le,
    setIntegral_const,cell,volume_real_Ico,← sub_div,add_sub_cancel_left,
    max_eq_left (by positivity),smul_eq_mul]
  ring

variable (neg : Bool) (β : ℝ)

theorem moving_limit : Tendsto
    (fun n : ℕ => (∑ i ∈ range n, moving neg β n i) / n) atTop (𝓝 0) := by
  let μ := MeasureTheory.volume.restrict (Set.Ico (0:ℝ) 1)
  let F (n : ℕ) := stair n (moving neg β n)
  have meas (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    apply Measurable.aestronglyMeasurable
    exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator measurableSet_Ico)
  have int : Integrable (fun _ => (1:ℝ)) μ :=
    (integrableOn_const.mpr (.inr (by rw [volume_Ico]; simp)) :
      IntegrableOn (fun _ => (1:ℝ)) (Set.Ico (0:ℝ) 1) MeasureTheory.volume)
  have bd (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := MeasureTheory.volume) (measurableSet_Ico
      (a := (0:ℝ)) (b := 1))] with x hx
    cases n with
    | zero => simp [F,stair]
    | succ n =>
      rw [Real.norm_eq_abs]
      unfold F
      rw [stair_val (Nat.succ_pos _) _ hx.1 hx.2]
      exact moving_bound neg β _ _
  have ex : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ∉ exceptional := by
    rw [ae_iff]
    simp only [not_not,Set.setOf_mem_eq]
    exact ((Set.countable_range badPoint).insert 0).measure_zero _
  have lim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem (μ := MeasureTheory.volume) (measurableSet_Ico
      (a := (0:ℝ)) (b := 1)),ae_restrict_of_ae ex] with x hx good
    have p : 0 < x := lt_of_le_of_ne hx.1 (fun e =>
      good (Set.mem_insert_iff.mpr (.inl e.symm)))
    apply (local_limit neg β p hx.2 good).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n l
    exact (stair_val l _ hx.1 hx.2).symm
  have h := tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ))
    (fun _ => (1:ℝ)) meas int bd lim
  rw [integral_zero] at h
  exact h.congr' (Eventually.of_forall (fun n => stair_integral n (moving neg β n)))

def rowScore (n : ℕ) := ∑ i ∈ range n, score (shifted neg β n i)

theorem boundary (n : ℕ) (p : 0 < n) :
    |(∑ j ∈ range n, moving neg β n j) - rowScore neg β n| ≤ 2*n.sqrt := by
  let f := fun i => score (shifted neg β n i)
  let a (k : ℕ) := ∑ i ∈ range n, f (k+i)
  have eq : (∑ j ∈ range n, moving neg β n j) = (∑ k ∈ range n.sqrt, a k) / n.sqrt := by
    unfold moving
    rw [←sum_div,sum_comm]
    congr 1
    apply sum_congr rfl
    intro k _
    exact sum_congr rfl (fun j _ => by rw [Nat.add_comm j k])
  have b (k : ℕ) (l : k ∈ range n.sqrt) : |a k-rowScore neg β n| ≤ 2*n.sqrt := by
    apply (shift_bound (f := f) (fun _ => score_bound _) n k).trans
    have h := (mem_range.mp l).le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)
  have s := (abs_sum_le_sum_abs _ _).trans (sum_le_sum b)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul] at s
  have z : (0:ℝ) < n.sqrt := by exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne,Nat.sqrt_eq_zero]; omega)
  rw [eq,div_sub' z.ne',abs_div,abs_of_pos z,div_le_iff₀ z,mul_comm (2*(n.sqrt:ℝ))]
  exact s

theorem score_limit : Tendsto (fun n : ℕ => rowScore neg β n / n) atTop (𝓝 0) := by
  have small := sqrt_small.const_mul 2
  rw [mul_zero] at small
  have l := (moving_limit neg β).sub small
  have u := (moving_limit neg β).add small
  rw [sub_zero] at l
  rw [add_zero] at u
  apply l.squeeze' u
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [← mul_div_assoc,← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [(abs_le.mp (boundary neg β n hn)).2]
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [(abs_le.mp (boundary neg β n hn)).1]

#print axioms score_limit
end
end OrdRanks.Average
