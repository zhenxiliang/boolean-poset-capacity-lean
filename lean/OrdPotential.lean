import OrdGrowth

/-!
# A periodic quadratic for averaging the ceiling error

For each integer z the polynomial (z-x)(z-x-1) majorizes the periodic
potential, with equality when z = ceil x. This gives two one-sided
estimates for a fixed small shift and avoids differentiating the sawtooth.
-/
namespace OrdRanks.Average
open Finset Real
noncomputable section
set_option maxHeartbeats 1400000

def score (x : ℝ) := 1 - 2*roundCost x
def pot (x : ℝ) := roundCost x * (roundCost x - 1)

theorem score_bound (x : ℝ) : |score x| ≤ 1 := by
  obtain ⟨l,r⟩ := round_bounds x
  rw [score,abs_le]
  constructor <;> linarith

theorem pot_bound (x : ℝ) : |pot x| ≤ 1 := by
  obtain ⟨l,r⟩ := round_bounds x
  rw [pot,abs_mul]
  exact mul_le_one₀ (by rw [abs_of_nonneg l]; exact r.le) (abs_nonneg _) (by
    rw [abs_le]; constructor <;> linarith)

theorem major (x : ℝ) (z : ℤ) : pot x ≤ (z-x)*(z-x-1) := by
  let k := z-⌈x⌉
  have e : (z : ℝ)-x = roundCost x + k := by unfold k roundCost; push_cast; ring
  rw [e,pot]
  obtain ⟨l,r⟩ := round_bounds x
  have h : 0 ≤ (k : ℝ)*(2*roundCost x+(k : ℝ)-1) := by
    rcases (show k ≤ -1 ∨ k = 0 ∨ 1 ≤ k by omega) with u|u|u
    · have q : (k : ℝ) ≤ -1 := by exact_mod_cast u
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · simp [u]
    have q : (1 : ℝ) ≤ k := by exact_mod_cast u
    exact mul_nonneg (by linarith) (by linarith)
  linarith

theorem move (x y : ℝ) (p : ℤ) :
    pot y - pot x ≤ score x * (y-x-p) + (y-x-p)^2 := by
  have h := major y (⌈x⌉ + p)
  rw [Int.cast_add] at h
  unfold pot score roundCost at *
  linarith

theorem local_error {d : ℝ} (hd : |d| ≤ 1) (x y : ℝ) (p : ℤ)
    (h : |y-x-p-d| ≤ d^2) :
    pot y - pot x ≤ score x * d + 5*d^2 := by
  have l : |y-x-p| ≤ 2*|d| := by
    have u := abs_sub_abs_le_abs_sub (y-x-p) d
    nlinarith [sq_abs d,abs_nonneg d]
  have a : (y-x-p)^2 ≤ 4*d^2 := by
    have z := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr l
    rw [sq_abs,mul_pow,sq_abs] at z
    linarith
  have b : score x * (y-x-p-d) ≤ 1 * d^2 := (le_abs_self (score x * (y-x-p-d))).trans (by
    rw [abs_mul]
    exact mul_le_mul (score_bound x) h (abs_nonneg _) zero_le_one)
  linarith [move x y p]

theorem sum_bound {f : ℕ → ℝ} (h : ∀ i, |f i| ≤ 1) (n : ℕ) :
    |∑ i ∈ range n, f i| ≤ n := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s := range n) (fun i _ => h i)

theorem shift_bound {f : ℕ → ℝ} (h : ∀ i, |f i| ≤ 1) (n r : ℕ) :
    |(∑ i ∈ range n, f (r+i)) - ∑ i ∈ range n, f i| ≤ 2*r := by
  have eq := sum_range_add f r n
  rw [Nat.add_comm,sum_range_add] at eq
  have a := sum_bound h r
  have b := sum_bound (f := fun i => f (n+i)) (fun _ => h _) r
  rw [abs_le] at *
  constructor <;> linarith

theorem block {d : ℝ} (hd : |d| ≤ 1) (f : ℕ → ℝ) (n r : ℕ) (p : ℤ)
    (h : ∀ i < n, |f (r+i) - f i - p - d| ≤ d^2) :
    |∑ i ∈ range n, score (f i)| * |d| ≤ 4*r + (n : ℝ)*(5*d^2) := by
  have l := sum_le_sum (s := range n)
    (fun i hi => local_error hd (f i) (f (r+i)) p (h i (mem_range.mp hi)))
  have rev (i : ℕ) (hi : i < n) :
      |f i - f (r+i) - (-p : ℤ) - -d| ≤ (-d)^2 := by
    rw [Int.cast_neg,neg_sq,show f i - f (r+i) - -(p : ℝ) - -d =
      -(f (r+i) - f i - (p : ℝ) - d) by ring,abs_neg]
    exact h i hi
  have u := sum_le_sum (s := range n) (fun i hi =>
    local_error (d := -d) (by rwa [abs_neg]) _ _ _ (rev i (mem_range.mp hi)))
  simp only [sum_add_distrib,sum_sub_distrib,←sum_mul,sum_const,card_range,nsmul_eq_mul,
    neg_sq,mul_neg,sum_neg_distrib] at l u
  have a := shift_bound (f := fun i => pot (f i)) (fun _ => pot_bound _) n r
  have b := shift_bound (f := fun i => score (f i)) (fun _ => score_bound _) n r
  have c := mul_le_mul b hd (abs_nonneg _) (by positivity)
  rw [←abs_mul,mul_one,sub_mul,abs_le] at c
  rw [abs_le] at a
  rw [←abs_mul,abs_le]
  constructor <;> linarith

#print axioms block
end
end OrdRanks.Average
