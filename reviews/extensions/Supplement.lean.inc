namespace AuditSupplement
open OrdRanks Real Finset BooleanExtensions
theorem dimensions :
    [0,1,2,3,4,5,6,7,8,9,10,20,50,100].map (fun m => dim (T m)) =
      [0,1,2,5,9,14,19,28,37,48,58,256,1693,6935] := by
  simp_rw [show ∀ n, dim (T n) = D (bin n) from fun n => dim_K (bin_pos n)]
  exact RowExamples.table
theorem exact_log_row (n : ℕ) (pos : 1 ≤ n) :
    |(∑ j ∈ range (n+1), log (n.choose j : ℝ)) -
      (((n:ℝ)^2/2 - (n:ℝ)/2 * log n) + (1-log (2*π)/2)*n)| ≤
      |log (2*π)/2| + 2 + 2*log n :=
  RowCheck.finite_bound n pos
#print axioms dimensions
#print axioms exact_log_row
end AuditSupplement
