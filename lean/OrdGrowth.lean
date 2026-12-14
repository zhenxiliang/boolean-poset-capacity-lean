import OrdLogs

/-!
# Full-capacity asymptotics and the rounding term
-/
namespace OrdRanks
open Finset Real Filter Asymptotics
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000

def phaseLog (n j : ℕ) := log (n.choose j : ℝ) / log 2
def roundCost (x : ℝ) := (⌈x⌉ : ℝ) - x
def rowRound (n : ℕ) := ∑ j ∈ range (n+1), roundCost (phaseLog n j)
def extraCost (n : ℕ) := if n = 0 then 0 else if n ≤ 3 then 1 else 2 * bonus n

theorem ceil_bits (n : ℕ) (l : 0 < n) :
    ⌈log (n : ℝ) / log 2⌉ = (bits n : ℤ) := by
  have log2 : 0 < log 2 := log_pos (by norm_num)
  by_cases e : n = 1
  · subst n; simp
  have b : 0 < bits n := Nat.clog_pos (by decide) (by omega)
  have lt : 2^(bits n-1) < n := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega)
  have gt : n ≤ 2^bits n := Nat.le_pow_clog (by decide) _
  rw [Int.ceil_eq_iff,Int.cast_natCast,lt_div_iff₀ log2,div_le_iff₀ log2]
  constructor
  · have h := log_lt_log (by positivity) (show (2:ℝ)^(bits n-1) < n by exact_mod_cast lt)
    rwa [log_pow,Nat.cast_sub b,Nat.cast_one] at h
  rw [←log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast gt)

theorem round_bounds (x : ℝ) : 0 ≤ roundCost x ∧ roundCost x < 1 := by
  unfold roundCost
  exact ⟨sub_nonneg.mpr (Int.le_ceil _),sub_lt_iff_lt_add'.mpr (Int.ceil_lt_add_one _)⟩

theorem round_row_bounds (n : ℕ) : 0 ≤ rowRound n ∧ rowRound n ≤ n+1 := by
  refine ⟨sum_nonneg (fun _ _ => (round_bounds _).1),?_⟩
  calc
    _ ≤ ∑ _j ∈ range (n+1), (1:ℝ) := sum_le_sum (fun _ _ => (round_bounds _).2.le)
    _ = _ := by simp

theorem extra_bound (n : ℕ) : extraCost n ≤ 2 := by
  unfold extraCost bonus
  split_ifs <;> omega

theorem dimension_split (n : ℕ) :
    (D (bin n) : ℝ) = logRow n / log 2 + rowRound n + extraCost n := by
  have z : D (bin n) = (∑ j ∈ range (n+1), bits (n.choose j)) + extraCost n := by
    rw [full_formula,← Fin.sum_univ_eq_sum_range (fun j => bits (n.choose j))]
    rfl
  rw [z,Nat.cast_add,Nat.cast_sum,logRow,rowRound,sum_div,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  have p := Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [roundCost,phaseLog,ceil_bits _ p,Int.cast_natCast]
  ring

theorem rounding_linear :
    (fun n : ℕ => rowRound n + extraCost n) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨4,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n l
  have b : (extraCost n : ℝ) ≤ 2 := by exact_mod_cast extra_bound n
  have p : (1:ℝ) ≤ n := by exact_mod_cast l
  obtain ⟨u,v⟩ := round_row_bounds n
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  linarith

/-- Alternative manuscript, formula (7). -/
theorem growth :
    (fun n : ℕ => (D (bin n) : ℝ) -
      ((n : ℝ)^2/(2*log 2) - (n : ℝ)/2*(log n/log 2))) =O[atTop]
      (fun n : ℕ => (n : ℝ)) := by
  have a : (fun n : ℕ => logRow n - mainTerm n) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
    apply isBigO_of_div_tendsto_nhds _ _ row_limit
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n h
    intro e
    exfalso
    exact (show (n : ℝ) ≠ 0 by positivity) e
  apply ((a.const_mul_left (log 2)⁻¹).add rounding_linear).congr _ (fun _ => rfl)
  intro n
  rw [dimension_split,mainTerm]
  ring

theorem extra_vanish : Tendsto (fun n : ℕ => (extraCost n : ℝ)/n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)) (fun _ => by positivity) ?_
  intro n
  have h : (extraCost n : ℝ) ≤ 2 := by exact_mod_cast extra_bound n
  exact div_le_div_of_nonneg_right h (by positivity)

#print axioms dimension_split
#print axioms growth
end
end OrdRanks
