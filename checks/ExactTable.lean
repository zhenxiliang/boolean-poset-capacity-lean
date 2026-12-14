import Capacity10
/-! All numerical entries of the table after (6), by kernel reduction.
The recurrence skips the exponential unfolding of Pascal's recursion. -/
open OrdRanks Finset
namespace RowExamples
set_option maxHeartbeats 1200000

def count : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n ≤ 1 then 0 else count k ((n+2-1)/2) + 1

def bitsFast (n : ℕ) := count n n

theorem count_ok {n k : ℕ} (e : n ≤ k) : bits n = count k n := by
  induction k generalizing n with
  | zero => exact Nat.clog_of_right_le_one (by omega) _
  | succ k ih =>
    rw [count]
    split
    · exact Nat.clog_of_right_le_one (by assumption) _
    · rw [← ih (show (n+2-1)/2 ≤ k by omega)]
      exact Nat.clog_of_two_le (by decide) (by omega)

theorem fast_ok (n : ℕ) : bits n = bitsFast n := count_ok le_rfl

def calcRow (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | k+1 => let a := calcRow m k
           (a.1+bitsFast a.2, a.2*(m-k)/(k+1))

theorem calc_ok (m k : ℕ) : calcRow m k = (B m k,m.choose k) := by
  induction k with
  | zero => simp [calcRow,B]
  | succ k ih =>
    rw [calcRow,ih,B_next,fast_ok]
    simp only [Prod.mk.injEq,true_and]
    apply Nat.div_eq_of_eq_mul_right (Nat.succ_pos _)
    rw [mul_comm (k+1),Nat.choose_succ_right_eq]

def estimate (m : ℕ) :=
  (calcRow m (m+1)).1 +
    (if m=0 then 0 else if m≤3 then 1 else 2*(if m=2^bitsFast m then 1 else 0))

theorem estimate_ok (m : ℕ) : D (bin m) = estimate m := by
  have t : ∑ i, bits (bin m i) = B m (m+1) := Fin.sum_univ_eq_sum_range
    (fun i => bits (m.choose i)) _
  rw [full_formula,t,estimate,calc_ok,bonus,fast_ok m]

theorem table :
    [0,1,2,3,4,5,6,7,8,9,10,20,50,100].map (fun m => D (bin m)) =
      [0,1,2,5,9,14,19,28,37,48,58,256,1693,6935] := by
  rw [show (fun m => D (bin m)) = estimate from funext estimate_ok]
  decide +kernel

#print axioms table
end RowExamples
