import LongGap

/-! Relative and logarithmic slack are related even when the supremum is
not attained. The extra zero in each set is preserved by the transform. -/
namespace Blocks
open Real
noncomputable section

theorem gap_exp {r m : ℕ} {x : ℝ} (hx : 0 < x) :
    (2:ℝ)^(-((r:ℝ)+m-logb 2 x)) = x/2^(r+m) := by
  rw [gap_log r m hx,rpow_def_of_pos (by norm_num)]
  have p : 0 < log 2 := log_pos (by norm_num)
  rw [neg_div,neg_neg,mul_div_cancel₀ _ p.ne',exp_log (by positivity)]

theorem delta_eq (r m h : ℕ) : Delta r m h = 1-(2:ℝ)^(-E r m h) := by
  let f := fun x : ℝ => 1-(2:ℝ)^(-x)
  have mono : Monotone f := fun _ _ le =>
    sub_le_sub_left (rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg le)) _
  have cont : Continuous f := by
    unfold f
    simp_rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    exact continuous_const.sub (continuous_const.mul continuous_id.neg).rexp
  have zero : f 0 = 0 := by simp [f]
  have form (x) (hx : x ∈ failed r m h) :
      f ((r:ℝ)+m-logb 2 x) = 1-x/(2:ℝ)^(r+m) := by
    unfold f
    rw [gap_exp (r:=r) (m:=m) (lt_of_lt_of_le (by norm_num) (failed_one hx))]
  apply le_antisymm
  · apply Delta_le
    · exact zero.symm.le.trans (mono (E_nonneg _ _ _))
    · intro x hx
      exact (form x hx).symm.le.trans (mono (gap_le_E hx))
  · let S := insert 0 ((fun x => (r:ℝ)+m-logb 2 x) '' failed r m h)
    let T := {x | f x ≤ Delta r m h}
    have inc : S ⊆ T := by
      rintro _ (rfl|⟨x,hx,rfl⟩)
      · exact zero.le.trans (Delta_nonneg _ _ _)
      · exact (form x hx).le.trans (fraction_le_Delta hx)
    have cl : IsClosed T := isClosed_le cont continuous_const
    exact closure_minimal inc cl (csSup_mem_closure (Set.insert_nonempty _ _) (E_bdd _ _ _))

#print axioms delta_eq
end
end Blocks
