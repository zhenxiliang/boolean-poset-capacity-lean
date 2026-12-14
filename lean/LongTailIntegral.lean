import LongGaussian

/-! Integral form of the uniform truncation estimate for the smaller
critical window. The comparison covers the full interval of coefficients. -/
namespace LongChains.Critical
open Real Filter MeasureTheory
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 850000
variable {c θ : ℝ}

theorem clipped_ray (pc : 0 < c) (pt : 0 < θ) (ht : θ ≤ 1) :
    (∫ x in Set.Ici (0:ℝ), min θ (profile c x)) =
      (J (θ*A c) - c*(θ*A c))/A c := by
  let t := θ*A c
  have tp : 0 < t := mul_pos pt (A_pos _)
  have cap : t ≤ A c := mul_le_of_le_one_left (A_pos _).le ht
  have s : area (clip t) c = c*t := by
    have e : Set.EqOn (clip t) (fun _ => t) (Set.uIcc 0 c) := by
      rw [Set.uIcc_of_le pc.le]
      intro x hx
      exact min_eq_right (cap.trans (A_mono hx.1 hx.2))
    rw [area,intervalIntegral.integral_congr e,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul]
  have eq : (fun x => min θ (profile c x)) = fun x => clip t (c+x)/A c := by
    funext x
    rw [profile_eq,clip,←min_div_div_right (A_pos _).le]
    change min θ _ = min _ (θ*A c/A c)
    rw [mul_div_cancel_right₀ _ (A_pos _).ne',min_comm]
  rw [eq]
  apply ray (((clip_cont t).comp (continuous_const.add continuous_id)).div_const _)
    (fun x => div_nonneg (le_min (A_pos _).le tp.le) (A_pos _).le)
  have top := tendsto_atTop_add_const_left atTop c (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim := (((tail_zero.comp top).const_sub (J t)).sub_const (c*t)).div_const (A c)
  rw [sub_zero] at lim
  apply lim.congr'
  filter_upwards [top.eventually (eventually_ge_atTop (level t))] with n hn
  simp only [Function.comp_apply,id_eq]
  rw [zero_add,intervalIntegral.integral_div,intervalIntegral.integral_comp_add_left,add_zero,
    ←area_add (clip_cont t),s,area_clip tp hn]

/-- Inequality (5), for q+θ = R(c)/c. -/
theorem cutoff_integral (pc : 0 < c) (low : c ≤ critical)
    (pt : 0 < θ) (ht : θ ≤ 1) (q : ℕ) (eq : (q:ℝ)+θ = R c/c) :
    θ*((q:ℝ)+1)*c ≤ ∫ x in Set.Ici (0:ℝ), min θ (exp (-c*x-x^2/2)) := by
  change _ ≤ ∫ x in Set.Ici (0:ℝ), min θ (profile c x)
  rw [clipped_ray pc pt ht,le_div_iff₀ (A_pos _),le_sub_iff_add_le]
  apply le_trans _ (truncation pc low pt ht)
  rw [←(eq_div_iff pc.ne').mp eq]
  exact le_of_eq (by ring)

#print axioms cutoff_integral
end
end LongChains.Critical
