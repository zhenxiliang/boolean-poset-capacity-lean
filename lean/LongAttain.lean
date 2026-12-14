import LongCriterion

/-! The diagonal choice for the sufficient half of (C).
Only the finite matching input enters the sufficiency direction. -/
namespace LongChains.Critical
open Real Filter Finset SymmetricChains BooleanExtensions
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 800000
variable {G : Type} [Fintype G] {p D : G → ℝ} {l : ℕ → G → ℕ}

theorem diagonal_choice (P : ℕ → ℕ → Prop) (ok : ∀ t, ∀ᶠ N in atTop, P t N) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ N in atTop, P (j N) N := by
  let j := fun N => Nat.findGreatest (fun t => P t N) N
  refine ⟨j,tendsto_atTop.mpr ?_,(ok 0).mono fun N h =>
    Nat.findGreatest_spec (P:=fun t => P t N) (Nat.zero_le _) h⟩
  intro t
  filter_upwards [eventually_ge_atTop t,ok t] with N le h
  exact Nat.le_findGreatest (P:=fun t => P t N) le h

theorem shrink_plan (discrete : DiscreteClaim) [Nonempty G]
    (pp : ∀ g, 0 < p g) (pd : ∀ g, 0 < D g)
    (lim : ∀ g, Tendsto (fun N => (l N g:ℝ)/√(N:ℝ)) atTop (𝓝 (D g)))
    (cut : CutTest p D) {a : ℝ} (pa : 0 < a) (lt : a < 1) :
    ∀ᶠ N in atTop, Packed (fun g => a*p g) l N := by
  apply discrete_to_groups discrete _ D l (fun g => mul_pos pa (pp g)) pd lim
  intro S h
  simp only [mul_assoc,←mul_sum]
  exact (mul_le_mul_of_nonneg_left (cut S h) pa.le).trans_lt
    (J_scale (sum_pos (s:=S) (fun g _ => pp g) h) pa lt)

theorem rounded_limit {a : ℕ → ℝ} (nn : ∀ n, 0 ≤ a n)
    (conv : Tendsto a atTop (𝓝 1)) {x : ℝ} (px : 0 < x) :
    Tendsto (fun n => (⌊a n*x*width n⌋₊:ℝ)/width n) atTop (𝓝 x) := by
  have co := conv.mul_const x
  rw [one_mul] at co
  have lo := co.sub (tendsto_const_nhds.div_atTop (a:=(1:ℝ)) width_grows)
  rw [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo co
  · intro n
    have u := Nat.lt_floor_add_one (a n*x*width n)
    dsimp only
    rw [sub_le_iff_le_add,←add_div,le_div_iff₀ (width_pos _)]
    exact u.le
  · intro n
    rw [div_le_iff₀ (width_pos _)]
    exact Nat.floor_le (mul_nonneg (mul_nonneg (nn n) px.le) (width_pos _).le)

theorem sufficient (discrete : DiscreteClaim) (pp : ∀ g, 0 < p g) (pd : ∀ g, 0 < D g)
    (lim : ∀ g, Tendsto (fun N => (l N g:ℝ)/√(N:ℝ)) atTop (𝓝 (D g)))
    (cut : CutTest p D) : Attainable p l := by
  cases isEmpty_or_nonempty G with
  | inl e =>
    exact ⟨fun _ _ => 0,fun g => isEmptyElim g,Eventually.of_forall fun _ =>
      ⟨fun i => isEmptyElim i.1,fun i => isEmptyElim i.1,fun g => isEmptyElim g⟩⟩
  | inr e =>
    let a := fun t => trim (t+2)
    have pos (t) : 0 < a t ∧ a t < 1 := trim_range (by omega)
    have ok (t) := shrink_plan discrete pp pd lim cut (pos t).1 (pos t).2
    obtain ⟨j,top,good⟩ := diagonal_choice _ ok
    have conv : Tendsto (fun n => a (j n)) atTop (𝓝 1) := by
      have u := (tendsto_one_div_atTop_nhds_zero_nat.comp ((tendsto_add_atTop_nat 2).comp top)).const_sub 1
      rw [sub_zero] at u
      exact u
    exact ⟨fun n g => ⌊a (j n)*p g*width n⌋₊,
      fun g => rounded_limit (fun n => (pos (j n)).1.le) conv (pp g),good⟩

theorem group_criterion (discrete : DiscreteClaim)
    (pp : ∀ g, 0 < p g) (pd : ∀ g, 0 < D g)
    (lim : ∀ g, Tendsto (fun N => (l N g:ℝ)/√(N:ℝ)) atTop (𝓝 (D g))) :
    Attainable p l ↔ CutTest p D :=
  ⟨necessary lim,sufficient discrete pp pd lim⟩

#print axioms group_criterion
end
end LongChains.Critical
