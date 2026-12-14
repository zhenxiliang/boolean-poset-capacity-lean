import ProbBase

/-! A symmetric Lovász local lemma for finite product laws. -/
namespace TestRounding
open Finset Real
open scoped Classical
noncomputable section
variable {I X J : Type*} [Fintype I] [Fintype X]

private def avoid (A : J → X → Prop) (s : Finset J) (x : X) : Prop :=
  ∀ j ∈ s, ¬ A j x

private theorem loss (q : Law X) (A : J → X → Prop) {r : ℝ} (hr : 0 ≤ r)
    (s t : Finset J) (sub : t ⊆ s)
    (step : ∀ u, u ⊂ s → ∀ j ∉ u, r * q.prob (avoid A u) ≤ q.prob (avoid A (insert j u))) :
    r ^ (s \ t).card * q.prob (avoid A t) ≤ q.prob (avoid A s) := by
  suffices h : ∀ v : Finset J, Disjoint v t → v ∪ t ⊆ s →
      r ^ v.card * q.prob (avoid A t) ≤ q.prob (avoid A (v ∪ t)) by
    simpa only [sdiff_union_of_subset sub] using h (s \ t) sdiff_disjoint
      (by rw [sdiff_union_of_subset sub])
  intro v
  induction v using Finset.induction_on with
  | empty => simp
  | @insert j v hj ih =>
    intro hd hv
    rw [insert_union] at hv ⊢
    obtain ⟨hjs,hvs⟩ := insert_subset_iff.mp hv
    have hjt := (disjoint_insert_left.mp hd).1
    have hjv : j ∉ v ∪ t := by simp [hj,hjt]
    have lt := (ssubset_iff_of_subset hvs).mpr ⟨j,hjs,hjv⟩
    rw [card_insert_of_not_mem hj, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (disjoint_insert_left.mp hd).2 hvs) hr).trans
      (step _ lt _ hjv)

private theorem localStep (q : Law X) (A : J → X → Prop) (N : J → Finset J)
    (d : ℕ) (hn : ∀ j, (N j).card ≤ d)
    (ind : ∀ j (t : Finset J), Disjoint t (N j) → j ∉ t →
      q.prob (fun x => A j x ∧ avoid A t x) = q.prob (A j) * q.prob (avoid A t))
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hp : ∀ j, q.prob (A j) ≤ (1-r) * r^d) (s : Finset J) :
    ∀ j ∉ s, r * q.prob (avoid A s) ≤ q.prob (avoid A (insert j s)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro j hj
    let t := s \ N j
    have sub : t ⊆ s := sdiff_subset
    have count : (s \ t).card ≤ d := by
      refine (card_le_card (t := N j) ?_).trans (hn j)
      intro i hi
      by_contra h
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
    have lower : r^d * q.prob (avoid A t) ≤ q.prob (avoid A s) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr' count) (q.prob_nn _)).trans
        (loss q A hr s t sub ih)
    have upper : q.prob (fun x => A j x ∧ avoid A s x) ≤ (1-r) * q.prob (avoid A s) := calc
      _ ≤ q.prob (fun x => A j x ∧ avoid A t x) :=
        q.prob_le fun _ h => ⟨h.1,fun i hi => h.2 i (sub hi)⟩
      _ = _ := ind j t sdiff_disjoint (fun h => hj (sub h))
      _ ≤ ((1-r) * r^d) * q.prob (avoid A t) :=
        mul_le_mul_of_nonneg_right (hp j) (q.prob_nn _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr hr')
    have eq : avoid A (insert j s) = fun x => ¬ A j x ∧ avoid A s x := by
      funext x
      simp [avoid]
    rw [eq]
    linarith only [q.prob_diff (A j) (avoid A s),upper]

private theorem symmetricBound {d : ℕ} (hd : 0 < d) {p : ℝ}
    (h : exp 1 * p * ((d:ℝ)+1) ≤ 1) :
    p ≤ (1 - ((d:ℝ) / (d+1))) * ((d:ℝ) / (d+1))^d := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have b : 1 ≤ exp 1 * ((d:ℝ)/(d+1))^d := by
    have a : (1/(d:ℝ) + 1)^d ≤ exp 1 := by
      simpa only [←exp_nat_mul, mul_one_div, div_self hd'.ne'] using
        pow_le_pow_left₀ (show 0 ≤ 1/(d:ℝ)+1 by positivity) (add_one_le_exp _) d
    have eq : (1/(d:ℝ)+1) * (d/(d+1)) = 1 := by field_simp; ring
    exact le_trans (by rw [←mul_pow,eq,one_pow]) (mul_le_mul_of_nonneg_right a
      (show 0 ≤ ((d:ℝ)/(d+1))^d by positivity))
  have eq : 1 - (d:ℝ)/(d+1) = 1/(d+1) := by field_simp
  rw [eq,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (exp_pos 1)
  rw [←mul_assoc]
  exact h.trans b

/-- The neighbourhood may include the event itself. A witness is in the positive
support in every coordinate, allowing laws with zero probability outcomes. -/
theorem localLemma [Fintype J] (p : I → Law X) (A : J → (I → X) → Prop)
    (s : J → Finset I) (ha : ∀ j, Local (s j) (A j)) (N : J → Finset J)
    (hn : ∀ j k, k ∉ N j → k ≠ j → Disjoint (s j) (s k))
    {d : ℕ} (hd : 0 < d) (hc : ∀ j, (N j).card ≤ d)
    {b : ℝ} (hb : exp 1 * b * ((d:ℝ)+1) ≤ 1) (hp : ∀ j, (joint p).prob (A j) ≤ b) :
    ∃ x : I → X, (∀ i, 0 < (p i).w (x i)) ∧ ∀ j, ¬ A j x := by
  let q := joint p
  let r := (d:ℝ)/(d+1)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by unfold r; rw [div_le_iff₀ (by positivity)]; linarith
  have ind : ∀ j (t : Finset J), Disjoint t (N j) → j ∉ t →
      q.prob (fun x => A j x ∧ avoid A t x) = q.prob (A j) * q.prob (avoid A t) := by
    intro j t dis hj
    refine independent p (ha j) ?_
    intro x y e
    unfold avoid
    refine forall_congr' fun k => forall_congr' fun hk => not_congr (ha k x y ?_)
    intro i hi
    exact e i (mem_compl.mpr fun h => disjoint_left.mp (hn j k (disjoint_left.mp dis hk)
      (fun eq => hj (eq ▸ hk))) h hi)
  have pos : 0 < q.prob (avoid A univ) := by
    apply lt_of_lt_of_le _ (loss q A hr.le univ ∅ (empty_subset _) fun u _ =>
      localStep q A N d hc ind hr.le hr' (fun j => (hp j).trans (symmetricBound hd hb)) u)
    have eq : q.prob (avoid A ∅) = 1 := by simp [Law.prob,avoid]
    rw [eq,mul_one]
    exact pow_pos hr _
  obtain ⟨x,hx,h⟩ := q.exists_of_pos pos
  exact ⟨x,joint_pos hx,fun j => h j (mem_univ j)⟩

end
end TestRounding
