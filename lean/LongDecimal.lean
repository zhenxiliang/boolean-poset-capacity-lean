import LongCritical
import Mathlib.Data.Real.Pi.Bounds

/-! Certified rounding of the transition point to three decimal places. -/
namespace LongChains.Critical
open Real intervalIntegral
noncomputable section
set_option maxHeartbeats 1200000

private def low (x : ℝ) := 1 - x^2/2 + x^4/8 - x^6/48
private def high (x : ℝ) := low x + x^8/384
private def L (x : ℝ) := x - x^3/6 + x^5/40 - x^7/336
private def H (x : ℝ) := L x + x^9/3456

private theorem low' (x : ℝ) : HasDerivAt low (-x+x^3/2-x^5/8) x := by
  have id := hasDerivAt_id' x
  unfold low
  convert ((((id.pow 2).div_const 2).const_sub 1).add ((id.pow 4).div_const 8)).sub
    ((id.pow 6).div_const 48) using 1
  norm_num
  ring

private theorem high' (x : ℝ) : HasDerivAt high (-x+x^3/2-x^5/8+x^7/48) x := by
  unfold high
  convert (low' x).add (((hasDerivAt_id' x).pow 8).div_const 384) using 1
  norm_num
  ring

private theorem L' (x : ℝ) : HasDerivAt L (low x) x := by
  have id := hasDerivAt_id' x
  unfold L low
  convert ((id.sub ((id.pow 3).div_const 6)).add ((id.pow 5).div_const 40)).sub
    ((id.pow 7).div_const 336) using 1
  norm_num
  ring

private theorem H' (x : ℝ) : HasDerivAt H (high x) x := by
  unfold H high
  convert (L' x).add (((hasDerivAt_id' x).pow 9).div_const 3456) using 1
  norm_num
  ring

private theorem test (z : ℝ) (hz : 0 ≤ z) : low z ≤ A z ∧ A z ≤ high z := by
  have l (x : ℝ) := (low' x).div (A_deriv x) (A_pos x).ne'
  have a : AntitoneOn (fun x => low x/A x) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun x _ => (l x).continuousAt.continuousWithinAt)
      (fun x _ => (l x).differentiableAt.differentiableWithinAt)
    rw [interior_Ici]
    intro x hx
    change 0 < x at hx
    rw [(l x).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    unfold low
    nlinarith only [mul_pos (pow_pos hx 7) (A_pos x)]
  have u (x : ℝ) := (high' x).div (A_deriv x) (A_pos x).ne'
  have b : MonotoneOn (fun x => high x/A x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (u x).continuousAt.continuousWithinAt)
      (fun x _ => (u x).differentiableAt.differentiableWithinAt)
    rw [interior_Ici]
    intro x hx
    change 0 < x at hx
    rw [(u x).deriv]
    apply div_nonneg _ (sq_nonneg _)
    unfold high low
    nlinarith only [mul_pos (pow_pos hx 9) (A_pos x)]
  have p := a Set.left_mem_Ici hz hz
  have q := b Set.left_mem_Ici hz hz
  dsimp only at p q
  rw [show low 0 = 1 by norm_num [low],A_zero,div_one,div_le_one (A_pos _)] at p
  rw [show high 0 = 1 by norm_num [high,low],A_zero,div_one,one_le_div (A_pos _)] at q
  exact ⟨p,q⟩

private theorem bracket (z : ℝ) (hz : 0 ≤ z) :
    L z + z*low z ≤ area A z + z*A z ∧ area A z + z*A z ≤ H z + z*high z := by
  have l : Continuous low := continuous_iff_continuousAt.mpr fun x => (low' x).continuousAt
  have h : Continuous high := continuous_iff_continuousAt.mpr fun x => (high' x).continuousAt
  have u := integral_mono_on (μ:=MeasureTheory.volume) hz (A_cont.intervalIntegrable _ _)
    (h.intervalIntegrable _ _) (fun x hx => (test x hx.1).2)
  have v := integral_mono_on (μ:=MeasureTheory.volume) hz (l.intervalIntegrable _ _)
    (A_cont.intervalIntegrable _ _) (fun x hx => (test x hx.1).1)
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => L' x) (l.intervalIntegrable _ _),
    show L 0 = 0 by norm_num [L],sub_zero] at v
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => H' x) (h.intervalIntegrable _ _),
    show H 0 = 0 by norm_num [H,L],sub_zero] at u
  exact ⟨add_le_add v (mul_le_mul_of_nonneg_left (test z hz).1 hz),
    add_le_add u (mul_le_mul_of_nonneg_left (test z hz).2 hz)⟩

theorem critical_decimal : 0.7515 < critical ∧ critical < 0.7525 := by
  have eq (z : ℝ) : T z = √(π/2) - area A z := by rw [T,←sqrt_inv,inv_div]
  have a : H 0.7515 + 0.7515*high 0.7515 < √(π/2) := by
    rw [lt_sqrt (by norm_num [H,L,high,low])]
    norm_num [H,L,high,low]
    linarith only [pi_gt_d4]
  have b : √(π/2) < L 0.7525 + 0.7525*low 0.7525 := by
    rw [sqrt_lt (by positivity) (by norm_num [L,low])]
    norm_num [L,low]
    linarith only [pi_lt_d4]
  have p : 0.7515 < R 0.7515 := by
    rw [R,lt_div_iff₀ (A_pos _),eq]
    linarith only [a,(bracket 0.7515 (by norm_num)).2]
  have q : R 0.7525 < 0.7525 := by
    rw [R,div_lt_iff₀ (A_pos _),eq]
    linarith only [b,(bracket 0.7525 (by norm_num)).1]
  constructor
  · apply lt_of_not_ge
    intro h
    have c := R_strict.antitoneOn critical_pos.le (by norm_num : (0:ℝ) ≤ 0.7515) h
    linarith [critical_eq]
  · exact lt_of_not_ge (fun h => not_lt_of_ge ((below (by norm_num)).mp h) q)

#print axioms critical_decimal
end
end LongChains.Critical
