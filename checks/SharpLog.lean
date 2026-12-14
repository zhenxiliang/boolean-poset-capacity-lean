import Capacity10

/-! Additional check of the O(log n) intermediate estimate in Alternative §5.
We give a finite logarithmic error, independent of the equidistribution proof. -/
open OrdRanks Real Finset Filter Stirling
open scoped Topology
namespace RowCheck
noncomputable section
set_option maxHeartbeats 1100000

def c := log (2*π)/2
def H (n : ℕ) := ∑ i ∈ range n, (1:ℝ)/((i:ℝ)+1)

theorem rewrite_correction (n : ℕ) : correction (n+1) =
    log (stirlingSeq (n+1)) + log 2/2 := by
  rw [correction,logFact,log_stirlingSeq_formula,log_div (by positivity) (by positivity),
    log_exp,log_mul (by norm_num) (by positivity)]
  ring

theorem diff (n : ℕ) : correction (n+1)-correction (n+2) ≤
    1/((n:ℝ)+1)-1/((n:ℝ)+2) := by
  rw [rewrite_correction n,rewrite_correction (n+1),add_sub_add_right_eq_sub]
  apply (log_stirlingSeq_sub_log_stirlingSeq_succ n).trans
  push_cast
  have a := Nat.cast_nonneg (α:=ℝ) n
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem correction_bounds (n : ℕ) :
    c ≤ correction (n+1) ∧ correction (n+1) ≤ c + 1/((n:ℝ)+1) := by
  have cv : Tendsto (fun n => correction (n+1)) atTop (𝓝 c) :=
    (tendsto_add_atTop_iff_nat 1).mpr correction_limit
  have decr : Antitone (fun n => correction (n+1)) := by
    intro i j le
    dsimp only
    rw [rewrite_correction,rewrite_correction]
    exact add_le_add_right (log_stirlingSeq'_antitone le) _
  have inc : Monotone (fun n => correction (n+1)-1/((n:ℝ)+1)) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [Nat.cast_succ]
    have := diff i
    rw [show (i:ℝ)+1+1=i+2 by ring]
    linarith
  have zero : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
    have lim : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop lim
  have lim := cv.sub zero
  rw [sub_zero] at lim
  exact ⟨le_of_tendsto cv ((eventually_ge_atTop n).mono (fun _ le => decr le)),
    sub_le_iff_le_add.mp (ge_of_tendsto lim ((eventually_ge_atTop n).mono (fun _ le => inc le)))⟩

theorem harmonic (k : ℕ) : H (k+1) ≤ 1 + log ((k:ℝ)+1) := by
  induction k with
  | zero => simp [H]
  | succ k ih =>
    have a := Nat.cast_nonneg (α:=ℝ) k
    have h := log_le_sub_one_of_pos (by positivity : 0 < ((k:ℝ)+1)/(k+2))
    rw [log_div (by positivity) (by positivity)] at h
    have e : ((k:ℝ)+1)/(k+2)-1 = -(1/(k+2)) := by field_simp;ring
    rw [e] at h
    rw [H,sum_range_succ _ (k+1),Nat.cast_succ,show (k:ℝ)+1+1=k+2 by ring]
    unfold H at ih
    linarith

theorem row_identity (n : ℕ) :
    logRow n = 2 * (∑ j ∈ range (n+1), (j:ℝ)*log j) - ((n:ℝ)+1)*logFact n := by
  induction n with
  | zero => simp [logRow,logFact]
  | succ n ih =>
    have h := row_next n
    rw [ih,log_fact_next] at h
    rw [sum_range_succ _ (n+1),log_fact_next,Nat.cast_succ]
    linarith

theorem finite_bound (n : ℕ) (hn : 1 ≤ n) :
    |logRow n - (mainTerm n + (1-c)*n)| ≤ |c| + 2 + 2*log n := by
  have b := sum_le_sum (s:=range n) (fun i _ => (correction_bounds i).2)
  have a := sum_le_sum (s:=range n) (fun i _ => (correction_bounds i).1)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at b
  rw [sum_const,card_range,nsmul_eq_mul] at a
  have h : H n ≤ 1+log n := by
    cases n with
    | zero => omega
    | succ j => rw [Nat.cast_succ];exact harmonic j
  have cn : c ≤ correction n ∧ correction n ≤ c+1 := by
    cases n with
    | zero => omega
    | succ j =>
      have q := correction_bounds j
      exact ⟨q.1,q.2.trans (add_le_add_left ((div_le_one (by positivity : 0 < (j:ℝ)+1)).mpr (by simp)) _)⟩
  unfold H at h
  have id : logRow n - (mainTerm n + (1-c)*n) =
      n*c - ∑ i ∈ range n, correction (i+1) - correction n/2 - log n/4 := by
    rw [exact_row,mainTerm,correction]
    ring
  rw [id,abs_le]
  have p := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  constructor <;> linarith [neg_le_abs c,le_abs_self c]

#print axioms finite_bound
#print axioms row_identity
end
end RowCheck
