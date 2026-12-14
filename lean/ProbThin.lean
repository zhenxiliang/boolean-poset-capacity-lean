import ProbGraph

/-! First round, independent thinning with a nonuniform probability per edge. -/
namespace TestRounding
open Finset
open scoped Classical
noncomputable section
variable {E I Y T : Type} [Fintype E] [Fintype I] [Fintype Y] [Fintype T]
variable {p : Scale} (A : Graph p E T)

structure Active (a : E → ℝ) : Prop where
  bit : ∀ e, a e = 0 ∨ a e = 1
  zero : ∀ e, e ∉ A.edges → a e = 0

namespace Active
variable {A} {a : E → ℝ}

theorem nn (h : Active A a) (e : E) : 0 ≤ a e := by rcases h.bit e with h|h <;> simp [h]
theorem le (h : Active A a) (e : E) : a e ≤ 1 := by rcases h.bit e with h|h <;> simp [h]
theorem pos (h : Active A a) (e : E) (k : a e ≠ 0) : 0 < A.x e := by
  apply lt_of_le_of_ne (A.nonneg e)
  intro he
  exact k (h.zero e fun w => (mem_filter.mp w).2 he.symm)

end Active

private def coin (a : ℝ) (h : 0 ≤ a) (k : a ≤ 1) : Law Bool where
  w b := if b then a else 1-a
  nn := by intro b; cases b <;> simp [h,sub_nonneg.mpr k]
  total := by simp

private def draw (e : E) : Law Bool :=
  coin (p.D * A.x e) (mul_nonneg p.Dp.le (A.nonneg e))
    (by rw [mul_comm,← le_div_iff₀ p.Dp]; exact A.cap e)

private def mark (e : E) (b : Bool) : ℝ := if e ∈ A.edges ∧ b = true then 1 else 0

private theorem mark_mean (e : E) (c : ℝ) :
    (draw A e).avg (fun b => mark A e b * c) = p.D * (A.x e * c) := by
  by_cases h : e ∈ A.edges
  · simp [draw,coin,mark,h,Law.avg,mul_assoc]
  · have z : A.x e = 0 := by
      by_contra k
      exact h (mem_filter.mpr ⟨mem_univ _,k⟩)
    simp [draw,coin,mark,h,Law.avg,z]

private theorem thin_general {Q : Type} [Fintype Q] (s : Sparse p.n E Q)
    (w : Q → E → ℝ) (hw : ∀ q e, 0 ≤ w q e ∧ w q e ≤ 1)
    (hs : ∀ q e, e ∈ A.edges → e ∉ s.foot q → w q e = 0)
    (hμ : ∀ q, mass A.x (w q) ≤ 1) :
    ∃ a, Active A a ∧ ∀ q, |mass a (w q) - p.D * mass A.x (w q)| ≤ p.ε * p.D := by
  let f := fun (q : Q) (_ : Unit) e b => mark A e b * w q e
  have bnd (i : E) : (s.edges.filter (fun e => id e = i)).card ≤ p.n := by
    refine le_trans (b := ({i} : Finset E).card) (card_le_card ?_) (by simpa using p.hn)
    exact fun e h => mem_singleton.mpr (mem_filter.mp h).2
  have hs' : ∀ q j e b, e ∉ s.foot q → f q j e b = 0 := by
    intro q j e b h
    by_cases k : e ∈ A.edges
    · simp [f,hs q e k h]
    · simp [f,mark,k]
  have lo : ∀ q j e b, 0 ≤ f q j e b := by
    intro q j e b
    unfold f mark
    split <;> simp [(hw q e).1]
  have hi : ∀ q j i b, pile id i (fun e => f q j e b) ≤ 1 := by
    intro q j i b
    rw [pile_id]
    unfold f mark
    split <;> simp [(hw q i).2]
  have hm : ∀ q j, (∑ e, (draw A (id e)).avg (f q j e)) = p.D * mass A.x (w q) := by
    intro q j
    unfold mass
    rw [mul_sum]
    exact sum_congr rfl fun e _ => mark_mean A e (w q e)
  have hm' (q : Q) (_ : Unit) : p.D * mass A.x (w q) ≤ 2 * p.D := by
    nlinarith only [mul_le_mul_of_nonneg_left (hμ q) p.Dp.le,p.Dp]
  obtain ⟨x,_,hx⟩ := sample p s id bnd (draw A) f (by simpa using p.hk)
    hs' (fun _ => 1) (fun _ => p.D) (fun q _ => p.D * mass A.x (w q))
    lo hi hm hm' (by intros; norm_num) (by intro q; dsimp only; linarith [p.dD,p.dp])
  refine ⟨fun e => mark A e (x e),⟨?_,?_⟩,fun q => hx q ()⟩
  · intro e
    unfold mark
    split <;> simp
  · intro e he
    simp [mark,he]

def indicator (g : E → I) (i : I) (e : E) : ℝ := if g e = i then 1 else 0

omit [Fintype I] in
@[simp] theorem mass_indicator (a : E → ℝ) (g : E → I) (i : I) :
    mass a (indicator g i) = pile g i a := by simp [mass,pile,sum_filter,indicator,mul_ite]

/-- First-round degree bounds and simultaneous control of every surviving test. -/
theorem roundOne (l : E → I) (r : E → Y)
    (sl : Size A.edges l p.n) (sr : Size A.edges r p.n)
    (hl : ∀ i, pile l i A.x = 1) (hr : ∀ y, pile r y A.x ≤ 1 - 4*p.ε) :
    ∃ a, Active A a ∧
      (∀ i, |pile l i a - p.D| ≤ p.ε * p.D) ∧
      (∀ y, pile r y a ≤ (1-3*p.ε)*p.D) ∧
      ∀ t, |mass a (A.c t) - p.D * A.μ t| ≤ p.ε * p.D := by
  let d : I ⊕ Y → Finset E := Sum.elim (loads A.edges l) (loads A.edges r)
  let v := fun e => ({Sum.inl (l e),Sum.inr (r e)} : Finset (I ⊕ Y))
  have count : ∀ z, (d z).card ≤ p.n := by rintro (i|y); exact sl i; exact sr y
  have inc : ∀ z e, e ∈ d z → e ∈ A.edges ∧ z ∈ v e := by
    rintro (i|y) e h
    · obtain ⟨h,k⟩ := mem_filter.mp h
      exact ⟨h,by simp [v,k]⟩
    · obtain ⟨h,k⟩ := mem_filter.mp h
      exact ⟨h,by simp [v,k]⟩
  let s := A.extend d v count (by intro e; simp [v]) inc
  let w : (I ⊕ Y) ⊕ T → E → ℝ := Sum.elim (Sum.elim (indicator l) (indicator r)) A.c
  have hw : ∀ q e, 0 ≤ w q e ∧ w q e ≤ 1 := by
    rintro ((i|y)|t) e
    · simp only [w,Sum.elim_inl,indicator]; split <;> simp
    · simp only [w,Sum.elim_inl,Sum.elim_inr,indicator]; split <;> simp
    · exact ⟨(A.coeff t e).1,(A.coeff t e).2.trans (div_le_self zero_le_one p.D1)⟩
  have hs : ∀ q e, e ∈ A.edges → e ∉ s.foot q → w q e = 0 := by
    rintro ((i|y)|t) e he h
    · exact if_neg (fun k => h (mem_filter.mpr ⟨he,k⟩))
    · exact if_neg (fun k => h (mem_filter.mpr ⟨he,k⟩))
    · exact A.not_foot _ _ h
  have hμ : ∀ q, mass A.x (w q) ≤ 1 := by
    rintro ((i|y)|t)
    · simp [w,hl]
    · simp only [w,Sum.elim_inl,Sum.elim_inr,mass_indicator]; linarith [hr y,p.he]
    · exact A.total t
  obtain ⟨a,ha,h⟩ := thin_general A s w hw hs hμ
  refine ⟨a,ha,fun i => ?_,fun y => ?_,fun t => h (.inr t)⟩
  · simpa [w,hl] using h (.inl (.inl i))
  · have k := (abs_le.mp (h (.inl (.inr y)))).2
    simp only [w,Sum.elim_inl,Sum.elim_inr,mass_indicator] at k
    linarith only [k,mul_le_mul_of_nonneg_left (hr y) p.Dp.le]

end
end TestRounding
