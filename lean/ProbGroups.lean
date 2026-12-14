import ProbSplit

/-! Assemble the first three sampling rounds. -/
namespace TestRounding
open Finset
open scoped Classical
noncomputable section
variable {E I Y T : Type} [Fintype E] [Fintype I] [Fintype Y] [Fintype T]
variable {p : Scale} (A : Graph p E T)

private theorem down {p : Scale} {u x : ℝ} (h : x ≤ u * p.D) : x / p.k ≤ u * p.d := by
  rw [div_le_iff₀ p.kp,mul_assoc,←p.hD]
  exact h

private theorem up {p : Scale} {u x : ℝ} (h : u * p.D ≤ x) : u * p.d ≤ x / p.k := by
  rw [le_div_iff₀ p.kp,mul_assoc,←p.hD]
  exact h

def same (l : E → I) (r : E → Y) (g : I → Color p) (h : Y → Color p)
    (a : E → ℝ) (e : E) := if g (l e) = h (r e) then a e else 0

omit [Fintype I] [Fintype Y] in
theorem Active.same {A : Graph p E T} {a : E → ℝ} (ha : Active A a)
    (l : E → I) (r : E → Y) (g : I → Color p) (h : Y → Color p) :
    Active A (same l r g h a) := by
  refine ⟨fun e => ?_,fun e he => ?_⟩
  · unfold TestRounding.same
    split
    · exact ha.bit e
    · exact Or.inl rfl
  · simp [TestRounding.same,ha.zero e he]

omit [Fintype I] [Fintype Y] in
private theorem same_left (l : E → I) (r : E → Y) (g : I → Color p) (h : Y → Color p)
    (a : E → ℝ) (i : I) :
    pile l i (same l r g h a) = pile l i (cut r h (g i) a) := by
  apply sum_congr rfl
  intro e he
  simp [same,cut,keep,(mem_filter.mp he).2,eq_comm]

omit [Fintype I] [Fintype Y] in
private theorem same_right (l : E → I) (r : E → Y) (g : I → Color p) (h : Y → Color p)
    (a : E → ℝ) (y : Y) :
    pile r y (same l r g h a) = pile r y (cut l g (h y) a) := by
  apply sum_congr rfl
  intro e he
  simp [same,cut,keep,(mem_filter.mp he).2]

omit [Fintype E] [Fintype I] [Fintype Y] in
private theorem same_cut (l : E → I) (r : E → Y) (g : I → Color p) (h : Y → Color p)
    (a : E → ℝ) (j : Color p) :
    cut l g j (same l r g h a) = cut r h j (cut l g j a) := by
  funext e
  by_cases k : g (l e) = j
  · simp [cut,keep,k,same,eq_comm]
  · simp [cut,keep,k]

def Scale.minDeg (p : Scale) := (1-2*p.ε)*p.d

theorem Scale.minPos (p : Scale) : 0 < p.minDeg :=
  mul_pos (by linarith [p.he']) p.dp

/-- In the final sparse graph only edges within a group survive. -/
structure Grouped (l : E → I) (r : E → Y) where
  a : E → ℝ
  g : I → Color p
  h : Y → Color p
  active : Active A a
  compatible : ∀ e, a e ≠ 0 → g (l e) = h (r e)
  left : ∀ i, p.minDeg ≤ pile l i a
  right : ∀ y, pile r y a ≤ p.minDeg
  cost : ∀ t j, mass (cut l g j a) (A.c t) ≤ (A.μ t + 3*p.ε) * (p.d / p.k)

set_option maxHeartbeats 700000 in
theorem grouped (l : E → I) (r : E → Y)
    (sl : Size A.edges l p.n) (sr : Size A.edges r p.n)
    (simple : ∀ a b, l a = l b → r a = r b → a = b)
    (hl : ∀ i, pile l i A.x = 1) (hr : ∀ y, pile r y A.x ≤ 1 - 4*p.ε) :
    Nonempty (Grouped A l r) := by
  obtain ⟨a,ha,hL,hR,hT⟩ := roundOne A l r sl sr hl hr
  have hD (i : I) : pile l i a ≤ 2 * p.D := by
    linarith only [(abs_le.mp (hL i)).2,mul_le_mul_of_nonneg_right p.e1 p.Dp.le]
  have h1 (y : Y) : pile r y a / p.k ≤ 2 * p.d := by
    exact down ((hR y).trans (mul_le_mul_of_nonneg_right (by linarith [p.he]) p.Dp.le))
  have h2 (j : Color p) (i : I) : pile l i a / p.D ≤ 2 := (div_le_iff₀ p.Dp).mpr (hD i)
  have h3 (t : T) : mass a (A.c t) / p.k ≤ (A.μ t + p.ε)*p.d := by
    apply down
    linarith only [(abs_le.mp (hT t)).2]
  have μ (t : T) : A.μ t ≤ 1 := A.total t
  have h4 (t : T) (_ : Color p) : mass a (A.c t) / p.k ≤ 2 * p.d :=
    (h3 t).trans (mul_le_mul_of_nonneg_right (by linarith [μ t,p.e1]) p.dp.le)
  obtain ⟨g,deg,cost⟩ := splitSide A l r sl sr simple ha (fun _ => a) (fun _ => ha)
    (by norm_num) (by linarith) h1 h2 h4
  have bound (y : Y) (j : Color p) : pile r y (cut l g j a) ≤ p.minDeg := by
    unfold Scale.minDeg
    linarith only [(abs_le.mp (deg y j)).2,down (p := p) (hR y)]
  have score (t : T) (j : Color p) :
      mass (cut l g j a) (A.c t) / p.k ≤ (A.μ t + 2*p.ε)*(p.d / p.k) := by
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ p.kp.le
    linarith only [(abs_le.mp (cost t j)).2,h3 t]
  have b1 (i : I) : pile l i a / p.k ≤ 2 * p.d := down (hD i)
  have b2 (j : Color p) (y : Y) : pile r y (cut l g j a) / p.D ≤ 1 / p.k := by
    rw [div_le_div_iff₀ p.Dp p.kp,one_mul,p.hD]
    apply mul_le_mul_of_nonneg_right _ p.kp.le
    exact (bound y j).trans (mul_le_of_le_one_left p.dp.le (by linarith [p.he]))
  have b3 (t : T) (j : Color p) :
      mass (cut l g j a) (A.c t) / p.k ≤ 2 * (p.d / p.k) :=
    (score t j).trans (mul_le_mul_of_nonneg_right (by linarith [μ t,p.he'])
      (div_nonneg p.dp.le p.kp.le))
  obtain ⟨h,deg',cost'⟩ := splitSide A r l sr sl (fun _ _ x y => simple _ _ y x)
    ha (fun j => cut l g j a) (ha.cut l g)
    (one_div_pos.mpr p.kp) (by
      rw [←mul_div_assoc,mul_one]; linarith [div_pos p.dp p.kp]) b1 b2 b3
  refine ⟨same l r g h a,g,h,ha.same _ _ _ _,?_,?_,?_,?_⟩
  · intro e hne
    by_contra k
    exact hne (if_neg k)
  · intro i
    rw [same_left,Scale.minDeg]
    have lo : (1-p.ε) * p.d ≤ pile l i a / p.k :=
      up (by linarith only [(abs_le.mp (hL i)).1])
    linarith only [lo,(abs_le.mp (deg' i (g i))).1]
  · intro y
    rw [same_right]
    exact bound _ _
  · intro t j
    rw [same_cut]
    linarith only [(abs_le.mp (cost' t j)).2,score t j]

namespace Grouped
variable {A} {l : E → I} {r : E → Y} (G : Grouped A l r)

omit [Fintype I] [Fintype Y] in
theorem sumCost (t : T) : mass G.a (A.c t) ≤ (A.μ t + 3*p.ε) * p.d := by
  have eq : mass G.a (A.c t) = ∑ j, mass (cut l G.g j G.a) (A.c t) := by
    rw [mass,←pile_total (G.g ∘ l)]
    apply sum_congr rfl
    intro j _
    simp [mass,cut,pile,sum_filter,keep,ite_mul]
    apply sum_congr rfl
    intro e _
    by_cases h : G.g (l e) = j <;> simp [h]
  rw [eq]
  apply (sum_le_sum fun j _ => G.cost t j).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  have := p.kp
  apply le_of_eq
  field_simp

omit [Fintype I] [Fintype Y] in
theorem oneCost (t : T) (j : Color p) : mass (cut l G.g j G.a) (A.c t) ≤ 2 / p.d := by
  apply (G.cost t j).trans
  rw [p.inv,←mul_div_assoc,mul_one]
  have h : A.μ t ≤ 1 := A.total t
  exact div_le_div_of_nonneg_right (by linarith [p.he']) p.dp.le
end Grouped

end
end TestRounding
