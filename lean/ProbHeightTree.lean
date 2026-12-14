import ProbHeightBalance

/-! Recursive allocation of components to anchor points. The proof controls
all boundary tests simultaneously, with no dependence on the recursion depth. -/
namespace HeightRounding.Box
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {I Q : Type} [Fintype I] [Fintype Q] {D : Box} {u h B : ℕ}

private theorem transfer (fit : D.Fits (2*u)) (hu : 2 ≤ u)
    (μ : ℝ) (M : Quad → ℝ) (mass : ∑ j, M j = μ*D.area)
    (bound : ∀ j, |M j - μ * (D.child j).area| ≤ 3*h)
    (f g : Point → ℝ) (test : D.Test f g) :
    (∑ j, (M j / (D.child j).area * (∑ z ∈ (D.child j).pts, f z) +
        err h u * (∑ z ∈ (D.child j).pts, g z))) ≤
      μ * (∑ z ∈ D.pts, f z) + err h (2*u) * (∑ z ∈ D.pts, g z) := by
  have hp : 0 < u := by omega
  have up : (0:ℝ) < u := Nat.cast_pos.mpr hp
  let b := 3*(h:ℝ)/u^2
  have bp : 0 ≤ b := by unfold b;positivity
  have dev (j) : |M j / (D.child j).area - μ| ≤ b := by
    have p := (fit.child j).pos hp
    rw [div_sub' p.ne',mul_comm _ μ,abs_div,abs_of_pos p]
    exact (div_le_div_of_nonneg_right (bound j) p.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (fit.child j).bound)
  obtain ⟨c,hc⟩ := oscillation fit (by omega) test
  have one (j) :
      M j / (D.child j).area * (∑ z ∈ (D.child j).pts, f z) ≤
       μ * (∑ z ∈ (D.child j).pts, f z) +
       (M j - μ*(D.child j).area)*c + b*(∑ z ∈ (D.child j).pts, |f z-c|) := by
    let a := M j / (D.child j).area
    have r : ∀ z ∈ (D.child j).pts, (a-μ)*(f z-c) ≤ b*|f z-c| := by
      intro z _
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (dev j) (abs_nonneg _)
    have e := sum_le_sum r
    rw [←mul_sum,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at e
    have eq : a * (D.child j).area = M j := div_mul_cancel₀ _ ((fit.child j).pos hp).ne'
    change a * _ ≤ _
    unfold area at *
    linarith only [e,congrArg (fun x : ℝ => x*c) eq]
  have r := sum_le_sum (s:=univ) (fun j _ => one j)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←sum_mul,
    sum_sub_distrib,←mul_sum,area_sum,mass,sub_self,zero_mul,add_zero,
    ←D.split f,←D.split (fun z => |f z-c|)] at r
  have s := mul_le_mul_of_nonneg_left hc bp
  have eq : b*(2*((2*u:ℕ):ℝ)) = 12*(h:ℝ)/u := by
    unfold b
    push_cast
    field_simp
    ring
  rw [←mul_assoc,eq] at s
  rw [sum_add_distrib,←mul_sum,←D.split g,←err_step hp]
  linarith only [r,s]

private theorem next_mass (fit : D.Fits (2*u)) (hu : 2 ≤ u)
    (M A : ℝ) (j : Quad)
    (mass : A ≤ D.area+6*h)
    (bound : |M - A / D.area * (D.child j).area| ≤ 3*h) :
    M ≤ (D.child j).area+6*h := by
  have p := fit.pos (by omega)
  have h1 := (fit.child j).pos (by omega)
  have e : A / D.area * (D.child j).area ≤ (D.child j).area+3*h := by
    rw [div_mul_eq_mul_div,div_le_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_right mass h1.le,
      mul_le_mul_of_nonneg_left (fit.small_child hu j) (Nat.cast_nonneg h : (0:ℝ) ≤ _)]
  linarith only [e,(abs_le.mp bound).2]

/-- The term 24 h / u reserves enough room for every further subdivision. -/
theorem distribute (d : ℕ) (hh : 1 ≤ h) (fit : D.Fits (2^d * base h))
    (a : I → Q → ℝ) (w : Weights a h B) (bp : (2*h)^400 ≤ B)
    (mass : ∀ q, ∑ i, a i q ≤ D.area + 6*h) :
    ∃ p : I → Point, (∀ i, p i ∈ D.pts) ∧ ∀ q f g, D.Test f g →
      ∑ i, a i q * f (p i) ≤ (∑ i, a i q) / D.area * (∑ z ∈ D.pts, f z)
        + err h (2^d * base h) * (∑ z ∈ D.pts, g z) := by
  induction d generalizing I D with
  | zero =>
    simp only [pow_zero,one_mul] at fit ⊢
    exact init_depth fit hh a w bp mass
  | succ d ih =>
    let u := 2^d * base h
    have hu : 2 ≤ u := (base_lower hh).1.trans (Nat.le_mul_of_pos_left _ (by positivity))
    rw [pow_succ',mul_assoc] at fit ⊢
    change D.Fits (2*u) at fit
    obtain ⟨p,b⟩ := splitWeights fit hu a w
    let T := fun j => {i // p i = j}
    let A := fun j (i : T j) => a i.val
    have r (j) : Weights (A j) h B :=
      ⟨fun i => w.nn i.val,fun i => w.total i.val,fun i => w.cap i.val,fun i => w.low i.val⟩
    have sm (j q) : ∑ i, A j i q ≤ (D.child j).area + 6*h :=
      next_mass fit hu _ _ j (mass q) (b j q)
    choose x hx xt using fun j => ih (fit.child j) (A j) (r j) (sm j)
    let X := fun i => x (p i) ⟨i,rfl⟩
    refine ⟨X,fun i => D.child_sub (p i) (hx (p i) ⟨i,rfl⟩),fun q f g test => ?_⟩
    have eq : (∑ i, a i q * f (X i)) =
        ∑ j, ∑ i : T j, A j i q * f (x j i) := by
      rw [←fiber_sum p (fun i => a i q * f (X i))]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      rintro ⟨i,rfl⟩ _
      rfl
    rw [eq]
    apply (sum_le_sum fun j _ => xt j q f g (test.sub j)).trans
    apply transfer fit hu _ (fun j => sumAt p a j q) _ (fun j => b j q) _ _ test
    unfold sumAt
    rw [fiber_sum p (fun i => a i q),div_mul_cancel₀ _ (fit.pos (by omega)).ne']

#print axioms distribute
end
end HeightRounding.Box
