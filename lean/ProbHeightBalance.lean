import ProbHeightBox

/-! Bias of an arbitrary subset under a subdivision. This is the dual
form of the edge-flow argument in Appendix A.2. -/
namespace HeightRounding.Box
open Finset
open scoped Classical
noncomputable section
variable {I Q : Type} [Fintype I] [Fintype Q] {D : Box} {u h B : ℕ}

def err (h u : ℕ) := 1/(h:ℝ) - 24*h/u
def base (h : ℕ) := 128*h^2

theorem base_lower (hh : 1 ≤ h) : 2 ≤ base h ∧ 2*h ≤ base h := by
  unfold base
  constructor <;> nlinarith

theorem err_low (hh : 1 ≤ h) (hl : base h ≤ u) :
    1 / (4*(h:ℝ)) ≤ err h u := by
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have hu : 0 < u := lt_of_lt_of_le (by have := (base_lower hh).1;omega) hl
  have up : (0:ℝ) < u := by exact_mod_cast hu
  have low : 128*(h:ℝ)^2 ≤ u := by unfold base at hl;exact_mod_cast hl
  rw [err,le_sub_iff_add_le]
  field_simp
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_le_mul_of_nonneg_right low hp.le,mul_pos hp (sq_pos_of_pos hp)]

theorem err_step (_hp : 0 < u) (h : ℕ) :
    err h u + 12*(h:ℝ)/u = err h (2*u) := by
  unfold err
  push_cast
  ring

/-- The oscillation estimate bounds the effect of any uniformly small
zero-sum perturbation of density. -/
theorem perturb (fit : D.Fits u) (hp : 0 < u)
    (a : Point → ℝ) (μ b : ℝ) (mass : ∑ z ∈ D.pts, a z = μ * D.area)
    (b0 : 0 ≤ b) (bound : ∀ z ∈ D.pts, |a z - μ| ≤ b)
    (f g : Point → ℝ) (test : D.Test f g) :
    ∑ z ∈ D.pts, a z * f z ≤ μ * (∑ z ∈ D.pts, f z) +
      b * (2*u) * (∑ z ∈ D.pts, g z) := by
  obtain ⟨c,hc⟩ := oscillation fit hp test
  have one (z : Point) (hz : z ∈ D.pts) :
      (a z - μ) * (f z-c) ≤ b * |f z-c| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (bound z hz) (abs_nonneg _)
  have e := sum_le_sum one
  simp only [mul_sub,sub_mul,sum_sub_distrib,←sum_mul,←mul_sum,sum_const,nsmul_eq_mul,mass] at e
  unfold area at *
  linarith only [e,mul_le_mul_of_nonneg_left hc b0]

theorem fiber_sum {J : Type} [Fintype J] [DecidableEq J] (p : I → J) (f : I → ℝ) :
    (∑ j, ∑ i : {i // p i = j}, f i.val) = ∑ i, f i := by
  rw [←sum_fiberwise univ p f]
  apply sum_congr rfl
  intro j _
  exact (sum_subtype _ (by simp) f).symm

def sumAt {J : Type} [Fintype J] [DecidableEq J] (p : I → J) (a : I → Q → ℝ) (j : J) (q : Q) :=
  ∑ i : {i // p i = j}, a i.val q

theorem splitWeights (fit : D.Fits (2*u)) (hu : 2 ≤ u)
    (a : I → Q → ℝ) (w : Weights a h B) :
    ∃ p : I → Quad, ∀ j q, |sumAt p a j q - (∑ i, a i q) / D.area * (D.child j).area| ≤ 3*h := by
  have pos := fit.pos (by omega)
  let pr := fun _i : I => fun j => (D.child j).area / D.area
  have prob : Blocks.Stochastic pr := by
    constructor
    · intro i j
      exact div_nonneg (fit.child j |>.pos (by omega)).le pos.le
    · intro i
      unfold pr
      rw [←sum_div,area_sum,div_self pos.ne']
  let use := fun (i : I) (j : Quad) (z : Quad × Q) => if j = z.1 then a i z.2 else 0
  have nn : ∀ i j z, 0 ≤ use i j z := by
    intro i j z
    unfold use
    split <;> simp [w.nn]
  have tot (i : I) (j : Quad) : ∑ z, use i j z ≤ h := by
    rw [Fintype.sum_prod_type_right]
    simpa [use] using w.total i
  obtain ⟨p,_,bound⟩ := Blocks.float use (h:ℝ) (by positivity) nn tot pr prob
  let δ := fun j q => sumAt p a j q - (∑ i, a i q) / D.area * (D.child j).area
  have sum (q : Q) : ∑ j, δ j q = 0 := by
    unfold δ sumAt
    rw [sum_sub_distrib,fiber_sum p (fun i => a i q),←mul_sum,area_sum,
      div_mul_cancel₀ _ pos.ne',sub_self]
  have one (j : Quad) (q : Q) : δ j q ≤ h := by
    have r := bound (j,q)
    have lhs : ∑ i, use i (p i) (j,q) = sumAt p a j q := by
      unfold sumAt
      rw [←sum_subtype (univ.filter (fun i => p i = j)) (by simp) (fun i => a i q)]
      rw [sum_filter]
    have rhs : Blocks.load use pr (j,q) = (∑ i, a i q) / D.area * (D.child j).area := by
      simp [Blocks.load,use,pr,mul_ite,←mul_sum]
      ring
    rw [lhs,rhs] at r
    unfold δ
    linarith only [r]
  refine ⟨p,fun j q => abs_le.mpr ⟨?_,?_⟩⟩
  · have r := sum_le_card_nsmul (univ.erase j) (fun i => δ i q) (h:ℝ) (fun i _ => one i q)
    rw [card_erase_of_mem (mem_univ j),card_univ,nsmul_eq_mul] at r
    norm_num [Quad] at r
    change -(3*(h:ℝ)) ≤ δ j q
    linarith only [r,sum q]
  · change δ j q ≤ _
    linarith [one j q,Nat.cast_nonneg h (α:=ℝ)]

theorem init_depth (fit : D.Fits (base h)) (hh : 1 ≤ h)
    (a : I → Q → ℝ) (w : Weights a h B) (bp : (2*h)^400 ≤ B)
    (mass : ∀ q, ∑ i, a i q ≤ D.area + 6*h) :
    ∃ p : I → Point, (∀ i, p i ∈ D.pts) ∧ ∀ q f g, D.Test f g →
      ∑ i, a i q * f (p i) ≤ (∑ i, a i q) / D.area * (∑ z ∈ D.pts, f z)
        + err h (base h) * (∑ z ∈ D.pts, g z) := by
  let u := base h
  have hu : 2 ≤ u := (base_lower hh).1
  have up : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have dp := fit.pos (by omega)
  have n : D.pts.card = Fintype.card ↥D.pts := (Fintype.card_coe D.pts).symm
  have d : D.area = Fintype.card ↥D.pts := by rw [area,n]
  letI : Nonempty ↥D.pts := Fintype.card_pos_iff.mp (by rw [←n]; exact Nat.cast_pos.mp dp)
  have du : (u:ℝ) ≤ D.area := (le_self_pow₀ up (by decide : 2 ≠ 0)).trans fit.bound
  have dh : 6*(h:ℝ) ≤ D.area := by
    apply le_trans _ du
    exact_mod_cast (show 6*h ≤ base h from Nat.mul_le_mul (by decide : 6 ≤ 128) (by simpa using Nat.pow_le_pow_right hh (by decide : 1 ≤ 2)))
  have bv : Fintype.card ↥D.pts ≤ (2*h)^20 := by
    rw [←n]
    apply fit.count.2.trans
    unfold base
    rw [mul_pow 2 h]
    have l : h^4 ≤ h^20 := Nat.pow_le_pow_right (by omega) (by decide)
    calc
      _ = 65536*h^4 := by ring
      _ ≤ _ := Nat.mul_le_mul (by norm_num) l
  obtain ⟨p,b⟩ := terminal hh bv bp a w (fun q => by rw [←d];linarith [mass q])
  refine ⟨fun i => (p i).val,fun i => (p i).property,fun q f g test => ?_⟩
  let A := fun z : Point => ∑ i, if (p i).val = z then a i q else 0
  have expr (k : Point → ℝ) : ∑ z ∈ D.pts, A z * k z = ∑ i, a i q * k (p i).val := by
    simp only [A,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  let μ := (∑ i, a i q) / D.area
  have total : ∑ z ∈ D.pts, A z = μ*D.area := by
    simpa [μ,div_mul_cancel₀ _ dp.ne'] using expr (fun _ => 1)
  have ha (z) (hz : z ∈ D.pts) : |A z - μ| ≤ 1/(8*(h:ℝ)*D.area) := by
    simpa only [A,μ,d,Subtype.ext_iff] using b q ⟨z,hz⟩
  have k : 1/(8*(h:ℝ)*D.area) * (2*u) ≤ err h u := by
    apply le_trans _ (err_low hh le_rfl)
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left du hp.le]
  rw [←expr]
  exact (perturb fit (by omega) A μ _ total (by positivity) ha f g test).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right k (sum_nonneg test.nn)) _)

end
end HeightRounding.Box
