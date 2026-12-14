import LongSharp

/-!
# A quantitative local central limit estimate by adjacent ratios
GPT、甄喜亮、胡涵

The interval endpoints in a telescoping sum bound all denominators.
This yields uniform errors without invoking Stirling's formula.
-/
namespace LongChains.Critical
open Real Finset SymmetricChains
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {N i j a : ℕ}

def A (z : ℝ) := exp (-(z^2/2))

theorem A_pos (z : ℝ) : 0 < A z := exp_pos _
theorem A_one (z : ℝ) : A z ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
theorem A_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : A y ≤ A x :=
  exp_le_exp.mpr (by nlinarith)

theorem choose_step (h : j < N/2) :
    let l := log (N.choose (j+1)) - log (N.choose j)
    0 ≤ l ∧ (N:ℝ)-2*j-1 ≤ ((N:ℝ)-j)*l ∧ ((j:ℝ)+1)*l ≤ (N:ℝ)-2*j-1 := by
  have p : (0:ℝ) < N.choose j := by exact_mod_cast Nat.choose_pos (show j ≤ N by omega)
  have q : (0:ℝ) < N.choose (j+1) := by exact_mod_cast Nat.choose_pos (show j+1 ≤ N by omega)
  have x : (j:ℝ) + 1 ≤ (N:ℝ) - j := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show j+1+j ≤ N by omega)
  have b : 0 < (N:ℝ)-j := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have e : (N.choose (j+1):ℝ)*((j:ℝ)+1) = N.choose j*((N:ℝ)-j) := by
    have e := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq N j)
    simpa only [Nat.cast_mul,Nat.cast_succ,Nat.cast_sub (show j ≤ N by omega)] using e
  have r : (N.choose (j+1):ℝ)/N.choose j = ((N:ℝ)-j)/((j:ℝ)+1) :=
    (div_eq_div_iff p.ne' (by positivity)).mpr (by rw [e,mul_comm])
  dsimp only
  rw [←log_div q.ne' p.ne',r]
  have t := log_le_sub_one_of_pos (div_pos b (show 0 < (j:ℝ)+1 by positivity))
  have s := log_le_sub_one_of_pos (div_pos (show 0 < (j:ℝ)+1 by positivity) b)
  rw [← inv_div,log_inv,inv_div] at s
  refine ⟨log_nonneg ((one_le_div (by positivity)).mpr x),?_,?_⟩
  · rw [le_sub_iff_add_le,le_div_iff₀ b] at s
    linarith
  · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)] at t
    linarith

theorem log_bounds (lo : a ≤ N/2) :
    let l := log (width N) - log (N.choose a)
    ((N:ℝ)-2*a)^2-1 ≤ 4*((N:ℝ)-a)*l ∧ 4*((a:ℝ)+1)*l ≤ ((N:ℝ)-2*a)^2 := by
  have path (j : ℕ) (aj : a ≤ j) (hi : j ≤ N/2) :
      let w := ((N:ℝ)-2*a)^2 - ((N:ℝ)-2*j)^2
      let l := log (N.choose j) - log (N.choose a)
      w ≤ 4*((N:ℝ)-a)*l ∧ 4*((a:ℝ)+1)*l ≤ w := by
    induction j, aj using Nat.le_induction with
    | base => simp
    | succ j aj ih =>
      obtain ⟨u,v⟩ := ih (by omega)
      obtain ⟨p,b,c⟩ := choose_step (N:=N) (j:=j) hi
      have a := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr aj) p
      simp only [Nat.cast_succ]
      constructor <;> nlinarith only [u,v,b,c,a]
  have e : ((N:ℝ)-2*((N/2:ℕ):ℝ))^2 ≤ 1 := by
    have u : 2*((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
    have v : (N:ℝ) ≤ 2*((N/2:ℕ):ℝ)+1 := by exact_mod_cast (show N ≤ 2*(N/2)+1 by omega)
    nlinarith
  obtain ⟨b,c⟩ := path _ lo le_rfl
  dsimp only [width]
  constructor <;> nlinarith only [b,c,e,sq_nonneg ((N:ℝ)-2*((N/2:ℕ):ℝ))]

theorem exp_error {x y δ : ℝ} (hx : 0 ≤ x) (he : 0 ≤ δ) (h : y-x ≤ δ) :
    exp (-x) - exp (-y) ≤ δ := by
  have e := add_one_le_exp (-(y-x))
  rw [show -(y-x) = -y - -x by ring,exp_sub,le_div_iff₀ (exp_pos _)] at e
  have l := exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  nlinarith only [e,mul_le_mul_of_nonneg_right h (exp_pos (-x)).le,
    mul_le_mul_of_nonneg_left l he]

#print axioms log_bounds
end
end LongChains.Critical
