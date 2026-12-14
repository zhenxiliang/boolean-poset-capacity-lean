import ProbThin

/-! Common color assignment for rounds two and three. -/
namespace TestRounding
open Finset
open scoped Classical
noncomputable section
variable {E I Y T : Type} [Fintype E] [Fintype I] [Fintype Y] [Fintype T]
variable {p : Scale} (A : Graph p E T)

abbrev Color (p : Scale) := Fin p.k

private def uniform (p : Scale) : Law (Color p) where
  w _ := 1 / p.k
  nn _ := by positivity
  total := by simp [Color,p.kp.ne']

def cut (l : E → I) (g : I → Color p) (j : Color p) (a : E → ℝ) :=
  keep (g ∘ l) j a

omit [Fintype I] in
theorem Active.cut {A : Graph p E T} {a : E → ℝ} (h : Active A a)
    (l : E → I) (g : I → Color p) (j : Color p) : Active A (cut l g j a) := by
  refine ⟨fun e => ?_, fun e he => ?_⟩
  · unfold TestRounding.cut keep
    split
    · exact h.bit _
    · exact Or.inl rfl
  · simp [TestRounding.cut,keep,h.zero e he]

private def choose (j : Color p) (w : E → ℝ) (e : E) (x : Color p) :=
  if x = j then w e else 0

private theorem choose_mean (j : Color p) (w : E → ℝ) :
    (∑ e, (uniform p).avg (choose j w e)) = (∑ e, w e) / p.k := by
  simp [choose,Law.avg,uniform,mul_ite,←mul_sum,div_eq_inv_mul]

omit [Fintype I] in
private theorem choose_pile (l : E → I) (i : I) (j x : Color p) (w : E → ℝ)
    (h : ∀ e, 0 ≤ w e) :
    pile l i (fun e => choose j w e x) ≤ pile l i w := by
  apply pile_le
  intro e _
  unfold choose
  split <;> simp [h]

omit [Fintype I] [Fintype Y] in
private theorem choose_degree (l : E → I) (r : E → Y) (g : I → Color p)
    (j : Color p) (a : E → ℝ) (y : Y) :
    (∑ e, choose j (keep r y a) e (g (l e))) = pile r y (cut l g j a) := by
  rw [←sum_keep]
  apply sum_congr rfl
  intro e _
  by_cases h : g (l e) = j <;> simp [choose,keep,cut,h]

omit [Fintype I] in
private theorem choose_mass (l : E → I) (g : I → Color p)
    (j : Color p) (a c : E → ℝ) :
    (∑ e, choose j (fun e => a e * c e) e (g (l e))) = mass (cut l g j a) c := by
  simp [mass,cut,keep,choose,ite_mul]

/-- Degree queries use the full surviving graph. Test queries may already be
restricted by colors on the opposite side. -/
theorem splitSide (l : E → I) (r : E → Y)
    (sl : Size A.edges l p.n) (sr : Size A.edges r p.n)
    (simple : ∀ a b, l a = l b → r a = r b → a = b)
    {a : E → ℝ} (ha : Active A a) (b : Color p → E → ℝ) (hb : ∀ j, Active A (b j))
    {B U : ℝ} (hB : 0 < B) (hz : p.d * B ≤ 2 * U)
    (hdeg : ∀ y, pile r y a / p.k ≤ 2 * p.d)
    (hcap : ∀ j i, pile l i (b j) / p.D ≤ B)
    (ht : ∀ t j, mass (b j) (A.c t) / p.k ≤ 2 * U) :
    ∃ g : I → Color p,
      (∀ y j, |pile r y (cut l g j a) - pile r y a / p.k| ≤ p.ε * p.d) ∧
      ∀ t j, |mass (cut l g j (b j)) (A.c t) - mass (b j) (A.c t) / p.k| ≤ p.ε * U := by
  let s := A.side r sr
  let w : Y ⊕ T → Color p → E → ℝ := Sum.elim
    (fun y _ => keep r y a) (fun t j e => b j e * A.c t e)
  let f := fun q j => choose j (w q j)
  let K : Y ⊕ T → ℝ := Sum.elim (fun _ => 1) (fun _ => B)
  let V : Y ⊕ T → ℝ := Sum.elim (fun _ => p.d) (fun _ => U)
  let M := fun q j => (∑ e, w q j e) / p.k
  have hs : ∀ q j e x, e ∉ s.foot q → f q j e x = 0 := by
    rintro (y|t) j e x h
    · have z : keep r y a e = 0 := by
        by_cases k : e ∈ A.edges
        · exact if_neg (fun eq => h (mem_filter.mpr ⟨k,eq⟩))
        · simp [keep,ha.zero e k]
      simp [f,w,choose,z]
    · simp [f,w,choose,A.not_foot t e h]
  have hn : ∀ q j e, 0 ≤ w q j e := by
    rintro (y|t) j e
    · simp only [w,Sum.elim_inl,keep]; split <;> simp [ha.nn]
    · exact mul_nonneg ((hb j).nn e) (A.coeff t e).1
  have lo : ∀ q j e x, 0 ≤ f q j e x := by
    intro q j e x
    unfold f choose
    split <;> simp [hn]
  have hi : ∀ q j i x, pile l i (fun e => f q j e x) ≤ K q := by
    intro q j i x
    apply (choose_pile l i j x (w q j) (hn q j)).trans
    cases q with
    | inl y => exact thin_pile _ _ simple a ha.le _ _
    | inr t => exact (pile_mass l i (b j) (A.c t) (hb j).nn
        (fun e => (A.coeff t e).2)).trans (hcap j i)
  have hm' : ∀ q j, M q j ≤ 2 * V q := by
    rintro (y|t) j
    · simpa [M,w,V] using hdeg y
    · exact ht t j
  have k : ∀ q, 0 < K q := by rintro (y|t); exact zero_lt_one; exact hB
  have z : ∀ q, p.d * K q ≤ 2 * V q := by
    rintro (y|t)
    · simp only [K,V,Sum.elim_inl]; linarith [p.dp]
    · exact hz
  obtain ⟨g,_,h⟩ := sample p s l sl (fun _ => uniform p) f (by simp [Color]) hs K V M
    lo hi (fun q j => choose_mean j (w q j)) hm' k z
  refine ⟨g,fun y j => ?_,fun t j => ?_⟩
  · simpa only [M,w,f,V,Sum.elim_inl,choose_degree,sum_keep] using h (.inl y) j
  · simpa only [M,w,f,V,Sum.elim_inr,choose_mass] using h (.inr t) j

end
end TestRounding
