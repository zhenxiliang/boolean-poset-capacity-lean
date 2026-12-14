import ProbScale

/-! Convert edge-level incidence bounds to simultaneous concentration for sums
in which many edges can share the same random variable. -/
namespace TestRounding
open Finset Real
open scoped Classical
noncomputable section
variable {E Q R X G : Type*} [Fintype E] [Fintype Q] [Fintype R] [Fintype X] [Fintype G]

def pile (src : E → R) (i : R) (f : E → ℝ) : ℝ :=
  ∑ e ∈ univ.filter (fun e => src e = i), f e

omit [Fintype R] in
theorem pile_nn {src : E → R} {i : R} {f : E → ℝ} (h : ∀ e, 0 ≤ f e) :
    0 ≤ pile src i f := sum_nonneg fun e _ => h e

omit [Fintype R] in
theorem pile_le {src : E → R} {i : R} {f g : E → ℝ}
    (h : ∀ e, src e = i → f e ≤ g e) : pile src i f ≤ pile src i g :=
  sum_le_sum fun e he => h e (mem_filter.mp he).2

omit [Fintype R] in
theorem pile_le_sum {src : E → R} {i : R} {f : E → ℝ} (h : ∀ e, 0 ≤ f e) :
    pile src i f ≤ ∑ e, f e := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ => h e

theorem pile_total (src : E → R) (f : E → ℝ) :
    ∑ i, pile src i f = ∑ e, f e := sum_fiberwise univ src f

private def parts (src : E → R) (f : E → X → ℝ) (i : R) (x : X) :=
  pile src i (fun e => f e x)

omit [Fintype X] in
private theorem parts_score (src : E → R) (f : E → X → ℝ) (x : R → X) :
    score (parts src f) x = ∑ e, f e (x (src e)) := by
  rw [←pile_total src]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro e he
  dsimp only
  rw [(mem_filter.mp he).2]

private theorem parts_mean (src : E → R) (f : E → X → ℝ) (P : R → Law X) :
    mean P (parts src f) = ∑ e, (P (src e)).avg (f e) := by
  rw [←pile_total src]
  apply sum_congr rfl
  intro i _
  unfold parts Law.avg pile
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  rw [(mem_filter.mp he).2]

/-- Edge supports, independent of the color index. -/
structure Sparse (n : ℕ) (E Q : Type*) where
  edges : Finset E
  foot : Q → Finset E
  hit : E → Finset Q
  count : ∀ q, (foot q).card ≤ n
  spread : ∀ e, (hit e).card ≤ n + 2
  valid : ∀ q e, e ∈ foot q → e ∈ edges
  incident : ∀ q e, e ∈ foot q → q ∈ hit e

/-- All four rounds use this result. The random contribution of a group of edges
is bounded as a whole, so no independence within a group is assumed. -/
theorem sample (p : Scale) (a : Sparse p.n E Q)
    (src : E → R) (bound : ∀ i, (a.edges.filter (fun e => src e = i)).card ≤ p.n)
    (P : R → Law X) (f : Q → G → E → X → ℝ) (kg : Fintype.card G ≤ p.k)
    (support : ∀ q j e x, e ∉ a.foot q → f q j e x = 0)
    (B U : Q → ℝ) (M : Q → G → ℝ)
    (hf : ∀ q j e x, 0 ≤ f q j e x)
    (hf' : ∀ q j i x, pile src i (fun e => f q j e x) ≤ B q)
    (hm : ∀ q j, (∑ e, (P (src e)).avg (f q j e)) = M q j)
    (hm' : ∀ q j, M q j ≤ 2 * U q) (hB : ∀ q, 0 < B q)
    (hz : ∀ q, p.d * B q ≤ 2 * U q) :
    ∃ x : R → X, (∀ i, 0 < (P i).w (x i)) ∧
      ∀ q j, |(∑ e, f q j e (x (src e))) - M q j| ≤ p.ε * U q := by
  let F := fun q : Q × G => parts src (f q.1 q.2)
  let S := fun q : Q × G => (a.foot q.1).image src
  let V := fun i => (a.edges.filter fun e => src e = i).biUnion
    fun e => (a.hit e) ×ˢ (univ : Finset G)
  have hs : ∀ q i, i ∉ S q → ∀ x, F q i x = 0 := by
    intro q i hi x
    apply sum_eq_zero
    intro e he
    exact support _ _ _ _ fun h => hi (mem_image.mpr ⟨e,h,(mem_filter.mp he).2⟩)
  have hv : ∀ q i, i ∈ S q → q ∈ V i := by
    intro q i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨a.valid _ _ he,rfl⟩,
      mem_product.mpr ⟨a.incident _ _ he,mem_univ _⟩⟩
  have hs' : ∀ q, (S q).card ≤ p.n := fun q => card_image_le.trans (a.count q.1)
  have hv' (i : R) : (V i).card ≤ p.n * ((p.n+2)*p.k) := by
    let s := a.edges.filter fun e => src e = i
    calc
      _ ≤ ∑ e ∈ s, ((a.hit e) ×ˢ (univ : Finset G)).card := card_biUnion_le
      _ ≤ ∑ _e ∈ s, (p.n+2)*p.k := sum_le_sum fun e _ => by
        rw [card_product,card_univ]
        exact Nat.mul_le_mul (a.spread e) kg
      _ = s.card * ((p.n+2)*p.k) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (bound i)
  have z (q : Q) : p.ε^2 * p.d / 16 ≤ p.ε^2 * U q / (8*B q) := by
    have := hB q
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (hz q) (sq_nonneg p.ε)]
  have m (q : Q × G) : mean P (F q) ≤ 2 * U q.1 := by
    rw [show F q = _ from (rfl : F q = parts src (f q.1 q.2)),parts_mean,hm]
    exact hm' _ _
  obtain ⟨x,hx,h⟩ := simultaneous P F S hs V hv hs' hv' le_rfl p.degpos
    (fun q => B q.1) (fun q => U q.1)
    (fun q i x => ⟨pile_nn fun e => hf _ _ e _,hf' _ _ _ _⟩)
    m (fun q => hB q.1) p.he p.e1 (fun q => z q.1) p.small
  refine ⟨x,hx,fun q j => ?_⟩
  simpa only [F,parts_score,parts_mean,hm] using h (q,j)

end
end TestRounding
