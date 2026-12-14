import ProbEstimateWide
import LongGap

/-! Convert the central-layer budget to bit slack, uniformly over all sizes
1 ≤ h ≤ m / 120. -/
namespace Route
open Real
noncomputable section
variable {m h : ℕ}

private theorem width_upper (m : ℕ) :
    (m.choose (m/2):ℝ) * √(m:ℝ) ≤ (2:ℝ)^m := by
  have b : (m.choose (m/2):ℝ)^2 * (m+1:ℝ) ≤ ((2:ℝ)^m)^2 := by
    exact_mod_cast SymmetricChains.middle_sq m
  have sq : ((m.choose (m/2):ℝ) * √(m:ℝ))^2 ≤ ((2:ℝ)^m)^2 := by
    rw [mul_pow,sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).trans b
  exact le_of_sq_le_sq sq (by positivity)

theorem narrow_allowance (hm : 2^30 ≤ m) (hh : 1 ≤ h) (hs : 120*h ≤ m)
    (hb : 100*(h:ℝ) ≤ √(m:ℝ)) :
    (2:ℝ)^m ≤ allowance m h * exp (92*((h:ℝ)/√(m:ℝ))) := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have rp : 0 < √(m:ℝ) := Real.sqrt_pos.mpr mp
  have hp : (1:ℝ) ≤ h := by exact_mod_cast hh
  let y := (h:ℝ)/√(m:ℝ)
  have yn : 0 ≤ y := by unfold y; positivity
  have yu : 100*y ≤ 1 := by
    unfold y
    rw [←mul_div_assoc,div_le_iff₀ rp,one_mul]
    exact hb
  have a : ((h-1:ℕ):ℝ)*m.choose (m/2) ≤ y * (2:ℝ)^m := by
    unfold y
    rw [div_mul_eq_mul_div,le_div_iff₀ rp,mul_assoc]
    exact mul_le_mul (by exact_mod_cast (Nat.sub_le h 1)) (width_upper m)
      (by positivity) (by positivity)
  have b : 1/(m:ℝ) ≤ y := by
    unfold y
    rw [div_le_div_iff₀ mp rp,one_mul]
    apply le_trans _ (le_mul_of_one_le_left mp.le hp)
    have r := sq_sqrt mp.le
    nlinarith
  have t := rel_allowance hm hh (show span h + 2*edge m ≤ m by unfold span edge; omega)
  have c : (1-46*y)*(2:ℝ)^m ≤ allowance m h := by
    have b' := mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ 2^m by positivity)
    simp only [div_eq_mul_inv] at b' t
    linarith only [a,b',t]
  have e : 1 ≤ (1-46*y) * exp (92*y) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (92*y)) (by linarith : 0 ≤ 1-46*y))
    nlinarith only [mul_le_mul_of_nonneg_left yu yn,sq_nonneg y]
  calc
    _ ≤ (1-46*y) * exp (92*y) * (2:ℝ)^m := le_mul_of_one_le_left (by positivity) e
    _ = (1-46*y) * (2:ℝ)^m * exp (92*y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c (exp_pos _).le

private theorem bit_loss {a z : ℝ} (hz : 0 ≤ z)
    (ht : (2:ℝ)^m ≤ a * exp z) : (m:ℝ) - logb 2 a ≤ 2*z := by
  have ha := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) ht) (exp_pos z).le
  have lb : (1:ℝ)/2 ≤ log 2 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h
    linarith
  have e := log_le_log (by positivity) ht
  rw [log_pow,log_mul ha.ne' (exp_pos z).ne',log_exp] at e
  rw [logb,sub_le_iff_le_add,←sub_le_iff_le_add',le_div_iff₀ (by linarith : 0 < log 2)]
  linarith only [e,mul_le_mul_of_nonneg_left lb hz]

/-- The explicit constant from the manuscript is more than sufficient in
both the small-loss range and the exponential range. -/
theorem log_allowance (hm : 2^30 ≤ m) (hh : 1 ≤ h) (hs : 120*h ≤ m) :
    (m:ℝ) - Real.logb 2 (allowance m h) ≤ (2:ℝ)^45 * Blocks.Psi m h := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hle : (h:ℝ) ≤ m := by exact_mod_cast (show h ≤ m by omega)
  have yn : 0 ≤ (h:ℝ)/√(m:ℝ) := by positivity
  have zn : 0 ≤ (h:ℝ)^2/m := by positivity
  have yl : (h:ℝ)/√(m:ℝ) ≤ m := by
    have s : 1 ≤ √(m:ℝ) := (le_sqrt (by norm_num) mp.le).mpr (by
      rw [one_pow]; exact_mod_cast (show 1 ≤ m by omega))
    exact (div_le_self (by positivity) s).trans hle
  have zl : (h:ℝ)^2/m ≤ m := by
    rw [div_le_iff₀ mp,←sq]
    exact pow_le_pow_left₀ (by positivity) hle _
  unfold Blocks.Psi
  rw [mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 2^45)]
  rcases le_total (100*(h:ℝ)) (√(m:ℝ)) with hb|hb
  · apply (bit_loss (by positivity) (narrow_allowance hm hh hs hb)).trans
    apply le_min <;> linarith only [yl,yn,zn]
  · apply (bit_loss (by positivity) (wide_allowance hm hs hb)).trans
    rw [mul_div_assoc 800000]
    apply le_min <;> linarith only [zl,yn,zn]

#print axioms log_allowance

end
end Route
