import LongCritical

/-!
# One truncation inequality for the entire lower window
GPT、甄喜亮、胡涵

Differentiate T² + x A T - A². The lower Mills bound makes the
derivative strictly negative. The resulting inequality for R implies
monotonicity of R/A above the crossing. Below the crossing R(x) ≥ x
already suffices. No numerical cutoff inside this window is needed.
-/
namespace LongChains.Critical
open Real Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 850000
variable {x c θ : ℝ}

theorem mills_quad (hx : 0 ≤ x) : 1 < R x^2 + x*R x := by
  let f := fun t => T t ^ 2 + t*A t*T t - A t ^ 2
  have cont : Continuous f :=
    ((T_cont.pow 2).add ((continuous_id.mul A_cont).mul T_cont)).sub (A_cont.pow 2)
  have neg (t : ℝ) (ht : 0 < t) : deriv f t < 0 := by
    have df := (((T_deriv t).pow 2).add
      (((hasDerivAt_id' t).mul (A_deriv t)).mul (T_deriv t))).sub ((A_deriv t).pow 2)
    unfold f
    rw [df.deriv]
    norm_num
    nlinarith only [mul_lt_mul_of_pos_left (mills_lower ht.le) (A_pos t)]
  have zero : Tendsto f atTop (𝓝 0) := by
    have h := ((tail_zero.pow 2).add (decayA.mul tail_zero)).sub (A_tends.pow 2)
    simpa [f] using h
  have pos := strict_pos_of_decay cont neg zero hx
  unfold f at pos
  unfold R
  have p := A_pos x
  field_simp
  rw [lt_div_iff₀ (by positivity)]
  nlinarith only [mul_pos pos p]

theorem ratio_rise : MonotoneOn (fun x => R x / A x) (Set.Ici critical) := by
  have der (z : ℝ) := (R_deriv z).div (A_deriv z) (A_pos z).ne'
  have c : Continuous (fun x => R x/A x) := R_cont.div A_cont (fun z => (A_pos z).ne')
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) c.continuousOn
  · exact fun z _ => (der z).differentiableAt.differentiableWithinAt
  rw [interior_Ici]
  intro z hz
  change critical < z at hz
  have p := critical_pos.trans hz
  have le : R z < z := lt_of_not_ge (mt (below p).mpr (not_le.mpr hz))
  have up : 1 < 2*z*R z := by
    nlinarith only [mills_quad p.le,mul_lt_mul_of_pos_right le (R_pos p.le)]
  rw [(der z).deriv]
  apply div_nonneg _ (sq_nonneg _)
  nlinarith only [mul_lt_mul_of_pos_right up (A_pos z)]

theorem relative (pc : 0 < c) (low : c ≤ critical) (h : c ≤ x) :
    c/A c * A x ≤ R x := by
  have hc := A_pos c
  rcases le_total x critical with l|l
  · have a : R x ≥ x := (below (pc.trans_le h)).mp l
    rw [div_mul_eq_mul_div,div_le_iff₀ hc]
    exact mul_le_mul (h.trans a) (A_mono pc.le h) (A_pos x).le (R_pos (pc.trans_le h).le).le
  · have cmp : c/A c ≤ R critical/A critical := by
      rw [critical_eq,div_le_div_iff₀ hc (A_pos _)]
      exact mul_le_mul low (A_mono pc.le low) (A_pos _).le critical_pos.le
    exact (le_div_iff₀ (A_pos x)).mp (cmp.trans (ratio_rise (Set.left_mem_Ici) l l))

def gain (c x : ℝ) := x + R x + c / A c * A x

theorem gain_rise (pc : 0 < c) (low : c ≤ critical) :
    MonotoneOn (gain c) (Set.Ici c) := by
  have der (z : ℝ) : HasDerivAt (gain c)
      (1+(z*R z-1)+c/A c*(-z*A z)) z :=
    ((hasDerivAt_id' z).add (R_deriv z)).add ((A_deriv z).const_mul _)
  have c : Continuous (gain c) :=
    continuous_iff_continuousAt.mpr fun _ => (der _).continuousAt
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) c.continuousOn
  · exact fun z _ => (der z).differentiableAt.differentiableWithinAt
  rw [interior_Ici]
  intro z hz
  rw [(der z).deriv]
  have p := relative pc low (le_of_lt hz)
  nlinarith only [mul_le_mul_of_nonneg_left p (pc.trans hz).le]

/-- The clipped capacity suffices for the group with one extra copy. -/
theorem truncation (pc : 0 < c) (low : c ≤ critical) (pt : 0 < θ) (ht : θ ≤ 1) :
    θ*A c * (c+R c+(1-θ)*c) ≤ J (θ*A c) := by
  let z := level (θ*A c)
  have t : 0 < θ*A c := mul_pos pt (A_pos _)
  have upper := (mul_le_of_le_one_left (A_pos c).le ht)
  have eq : A z = θ*A c := level_eq t (upper.trans (A_one _))
  have le : c ≤ z := by
    have e : A z ≤ A c := eq.le.trans upper
    rw [A,A,exp_le_exp] at e
    have zn : 0 ≤ z := level_nn _
    nlinarith
  have v := gain_rise pc low Set.left_mem_Ici le le
  unfold gain at v
  rw [div_mul_cancel₀ _ (A_pos c).ne',eq,
    show c/A c * (θ*A c) = θ*c by have := A_pos c; field_simp; ring] at v
  have b : c+R c+(1-θ)*c ≤ z+R z := by linarith
  have j := J_at (show 0 ≤ z from level_nn _)
  rw [eq] at j
  rw [j]
  exact mul_le_mul_of_nonneg_left b t.le

#print axioms truncation
end
end LongChains.Critical
