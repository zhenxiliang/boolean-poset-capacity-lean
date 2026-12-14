import LongCLT

/-! The Gaussian tail and its Mills ratio, including elementary
upper and lower bounds and the derivative identity. -/
namespace LongChains.Critical
open Real Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1100000
variable {z : ℝ}

@[simp] theorem A_zero : A 0 = 1 := by simp [A]

@[simp] theorem T_zero : T 0 = √(π/2) := by
  rw [T,area_zero,sub_zero,←sqrt_inv,inv_div]

theorem A_deriv (x : ℝ) : HasDerivAt A (-x*A x) x := by
  unfold A
  convert (((hasDerivAt_id' x).pow 2).div_const 2).neg.exp using 1
  norm_num
  ring

theorem T_deriv (x : ℝ) : HasDerivAt T (-A x) x :=
  (area_deriv A_cont x).const_sub _

theorem T_strict : StrictAnti T := by
  apply strictAnti_of_deriv_neg
  intro x
  rw [(T_deriv x).deriv]
  exact neg_neg_of_pos (A_pos x)

theorem T_nonneg (hz : 0 ≤ z) : 0 ≤ T z := by
  apply ge_of_tendsto (tail_tends hz (radius_tends hz))
  exact Eventually.of_forall fun _ => by unfold tail; positivity

theorem T_pos (hz : 0 ≤ z) : 0 < T z :=
  lt_of_le_of_lt (T_nonneg (show 0 ≤ z+1 by linarith)) (T_strict (by linarith))

theorem T_upper (hz : 0 ≤ z) : T z ≤ (√(2/π))⁻¹ * (2 * A z) := by
  have c := radius_tends hz
  apply le_of_tendsto_of_tendsto (tail_tends hz c)
    (total_tends.mul (((A_cont.tendsto z).comp c).const_mul 2))
  filter_upwards [eventual_fit hz c,eventually_ge_atTop 1] with N hN pos
  have p := tail_bound (N:=N) (d:=radius z N) pos (by omega)
  dsimp only [Function.comp_apply,tail,total,A]
  rw [div_pow,sq_sqrt (by positivity),div_div _ (N:ℝ) 2,mul_comm (N:ℝ) 2]
  exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right p (by positivity))
    (by positivity)).trans (le_of_eq (by ring))

theorem decayA : Tendsto (fun x : ℝ => x*A x) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (tendsto_const_nhds.div_atTop (a:=(2:ℝ)) tendsto_id)
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact mul_nonneg hx (A_pos _).le
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [id_eq,A,exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hx]
    nlinarith [add_one_le_exp (x^2/2)]

theorem decayT : Tendsto (fun x : ℝ => x*T x) atTop (𝓝 0) := by
  have t := decayA.const_mul ((√(2/π))⁻¹ * 2)
  rw [mul_zero] at t
  apply squeeze_zero' _ _ t
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact mul_nonneg hx (T_nonneg hx)
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact (mul_le_mul_of_nonneg_left (T_upper hx) hx).trans (le_of_eq (by ring))

theorem tail_zero : Tendsto T atTop (𝓝 0) := by
  apply squeeze_zero' _ _ decayT
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact T_nonneg hx
  · filter_upwards [eventually_ge_atTop 1] with x hx
    exact le_mul_of_one_le_left (T_nonneg (by linarith)) hx

theorem A_tends : Tendsto A atTop (𝓝 0) := by
  apply squeeze_zero' _ _ decayA
  · exact Eventually.of_forall fun _ => (A_pos _).le
  · filter_upwards [eventually_ge_atTop 1] with x hx
    exact le_mul_of_one_le_left (A_pos _).le hx

theorem strict_pos_of_decay {f : ℝ → ℝ} (cont : Continuous f)
    (dec : ∀ x : ℝ, 0 < x → deriv f x < 0) (zero : Tendsto f atTop (𝓝 0))
    (hz : 0 ≤ z) : 0 < f z := by
  have anti : StrictAntiOn f (Set.Ici 0) := strictAntiOn_of_deriv_neg (convex_Ici _)
    cont.continuousOn (by rw [interior_Ici]; exact dec)
  have pos : 0 ≤ z+1 := by linarith
  have low : 0 ≤ f (z+1) := by
    apply le_of_tendsto zero
    filter_upwards [eventually_ge_atTop (z+1)] with x hx
    exact anti.antitoneOn pos (pos.trans hx) hx
  exact low.trans_lt (anti hz pos (by linarith))

theorem mills_upper (hz : 0 ≤ z) : z*T z < A z := by
  have t := A_tends.sub decayT
  rw [sub_zero] at t
  apply sub_pos.mp
  apply strict_pos_of_decay (f:=fun x => A x-x*T x)
    (A_cont.sub (continuous_id.mul T_cont)) _ t hz
  intro x hx
  rw [((A_deriv x).sub ((hasDerivAt_id' x).mul (T_deriv x))).deriv]
  linarith [T_pos hx.le]

theorem mills_lower (hz : 0 ≤ z) : z*A z < (1+z^2)*T z := by
  have t : Tendsto (fun x : ℝ => (1+x^2)*T x - x*A x) atTop (𝓝 0) := by
    have small : Tendsto (fun x : ℝ => x^2*T x) atTop (𝓝 0) := by
      apply squeeze_zero' _ _ decayA
      · filter_upwards [eventually_ge_atTop 0] with x hx
        exact mul_nonneg (sq_nonneg x) (T_nonneg hx)
      · filter_upwards [eventually_ge_atTop 0] with x hx
        rw [sq,mul_assoc]
        exact mul_le_mul_of_nonneg_left (mills_upper hx).le hx
    have z := (tail_zero.add small).sub decayA
    rw [add_zero,sub_zero] at z
    exact z.congr' (Eventually.of_forall fun _ => by ring)
  apply sub_pos.mp
  apply strict_pos_of_decay (f:=fun x => (1+x^2)*T x-x*A x)
    (((continuous_const.add (continuous_id.pow 2)).mul T_cont).sub (continuous_id.mul A_cont))
    _ t hz
  intro x hx
  rw [(((((hasDerivAt_id' x).pow 2).const_add 1).mul (T_deriv x)).sub
    ((hasDerivAt_id' x).mul (A_deriv x))).deriv]
  norm_num
  nlinarith [mills_upper hx.le]

theorem R_cont : Continuous R := T_cont.div A_cont (fun z => (A_pos z).ne')
theorem R_pos (hz : 0 ≤ z) : 0 < R z := div_pos (T_pos hz) (A_pos _)
theorem R_mul (z : ℝ) : R z * A z = T z := div_mul_cancel₀ _ (A_pos _).ne'

theorem R_deriv (z : ℝ) : HasDerivAt R (z*R z-1) z := by
  unfold R
  convert (T_deriv z).div (A_deriv z) (A_pos _).ne' using 1
  have := A_pos z
  field_simp
  ring

theorem R_strict : StrictAntiOn R (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) R_cont.continuousOn
  rw [interior_Ici]
  intro x hx
  rw [(R_deriv x).deriv,sub_neg,R,←mul_div_assoc,div_lt_iff₀ (A_pos _),one_mul]
  exact mills_upper (le_of_lt hx)

theorem rise : StrictMonoOn (fun x => x+R x) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (show Continuous (fun x : ℝ => x+R x) from continuous_id.add R_cont).continuousOn
  rw [interior_Ici]
  intro x hx
  change 0 < x at hx
  rw [((hasDerivAt_id' x).add (R_deriv x)).deriv]
  linarith [mul_pos hx (R_pos hx.le)]

#print axioms mills_lower
#print axioms rise
end
end LongChains.Critical
