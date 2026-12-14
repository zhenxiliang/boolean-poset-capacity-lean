import ProbGroups
import ProbBirkhoff

/-! The last round. Draw one independent copy of a global matching for each
(block, color) pair and read only the restriction to that pair. All supported
matchings respect the same partition, hence the assembled map is injective. -/
namespace TestRounding
open Finset
open scoped Classical
noncomputable section
variable {I Y T Block : Type} [Fintype I] [Fintype Y] [Fintype T] [Fintype Block]
variable {p : Scale} {A : Graph p (I × Y) T}

theorem rowSum (a : I × Y → ℝ) (i : I) : pile Prod.fst i a = ∑ y, a (i,y) := by
  rw [pile,sum_filter,Fintype.sum_prod_type_right]
  simp

theorem colSum (a : I × Y → ℝ) (y : Y) : pile Prod.snd y a = ∑ i, a (i,y) := by
  rw [pile,sum_filter,Fintype.sum_prod_type]
  simp

theorem Law.avg_indicator {X : Type} [Fintype X] (P : Law X) (S : X → Prop) (a : ℝ) :
    P.avg (fun x => if S x then a else 0) = a * P.prob S := by
  rw [Law.prob,←Law.avg_scale]
  congr 1
  funext x
  by_cases h : S x <;> simp [h]

namespace Grouped
variable (G : Grouped A Prod.fst Prod.snd)

def frac (i : I) (y : Y) := G.a (i,y) / pile Prod.fst i G.a

theorem dpos (i : I) : 0 < pile Prod.fst i G.a := p.minPos.trans_le (G.left i)

theorem fracNN (i : I) (y : Y) : 0 ≤ G.frac i y :=
  div_nonneg (G.active.nn _) (G.dpos _).le

theorem fracRow (i : I) : ∑ y, G.frac i y = 1 := by
  simp only [frac,div_eq_mul_inv,←sum_mul,←rowSum]
  exact mul_inv_cancel₀ (G.dpos i).ne'

theorem fracBound (i : I) (y : Y) : G.frac i y ≤ G.a (i,y) / p.minDeg :=
  div_le_div_of_nonneg_left (G.active.nn _) p.minPos (G.left i)

theorem fracCol (y : Y) : ∑ i, G.frac i y ≤ 1 := by
  apply (sum_le_sum fun i _ => G.fracBound i y).trans
  simp only [div_eq_mul_inv,←sum_mul,←colSum]
  rw [←div_eq_mul_inv,div_le_iff₀ p.minPos,one_mul]
  exact G.right y

theorem fracEdge (i : I) (y : Y) (h : 0 < G.frac i y) :
    G.a (i,y) = 1 ∧ 0 < A.x (i,y) := by
  have z : G.a (i,y) ≠ 0 := by
    intro k
    simp [frac,k] at h
  exact ⟨(G.active.bit _).resolve_left z,G.active.pos _ z⟩

private def value (t : T) (e : I × Y) (σ : Equiv.Perm (I ⊕ Y)) : ℝ :=
  if σ (.inl e.1) = .inr e.2 then G.a e * A.c t e else 0

private theorem value_le (t : T) (e : I × Y) (σ : Equiv.Perm (I ⊕ Y)) :
    0 ≤ G.value t e σ ∧ G.value t e σ ≤ G.a e * A.c t e := by
  have h := mul_nonneg (G.active.nn e) (A.coeff t e).1
  unfold value
  split <;> simp [h]

private theorem value_avg (P : Law (Equiv.Perm (I ⊕ Y)))
    (hP : ∀ i y, P.prob (fun σ => σ (.inl i) = .inr y) = G.frac i y)
    (t : T) (e : I × Y) :
    P.avg (G.value t e) ≤ G.a e * A.c t e / p.minDeg := by
  have eq : P.avg (G.value t e) = G.a e * A.c t e * G.frac e.1 e.2 := by
    rw [←hP,←Law.avg_indicator]
    congr 1
    funext σ
    by_cases h : σ (.inl e.1) = .inr e.2 <;> simp [value,h]
  rw [eq]
  rcases G.active.bit e with k|k
  · simp [k]
  · have b := G.fracBound e.1 e.2
    rw [Prod.mk.eta,k] at b
    rw [k,one_mul]
    simpa [←mul_div_assoc] using mul_le_mul_of_nonneg_left b (A.coeff t e).1

private theorem value_total (P : Law (Equiv.Perm (I ⊕ Y)))
    (hP : ∀ i y, P.prob (fun σ => σ (.inl i) = .inr y) = G.frac i y)
    (t : T) : ∑ e, P.avg (G.value t e) ≤ A.μ t + 6*p.ε := by
  apply (sum_le_sum fun e _ => G.value_avg P hP t e).trans
  simp only [div_eq_mul_inv, ←sum_mul]
  rw [←div_eq_mul_inv,div_le_iff₀ p.minPos]
  apply (G.sumCost t).trans
  rw [Scale.minDeg,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ p.dp.le
  have h : A.μ t ≤ 1 := A.total t
  nlinarith only [mul_le_mul_of_nonneg_left h p.he.le,
    mul_le_mul_of_nonneg_left p.he' p.he.le]

def key (L : I → Block) (e : I × Y) := (L e.1,G.g e.1)

omit [Fintype Block] in
private theorem value_bound (L : I → Block) (t : T) (u : Block × Color p)
    (σ : Equiv.Perm (I ⊕ Y)) :
    pile (G.key L) u (fun e => G.value t e σ) ≤ 2 / p.d := by
  apply le_trans _ (G.oneCost t u.2)
  let w := cut Prod.fst G.g u.2 G.a
  have h (e : I × Y) : 0 ≤ w e * A.c t e :=
    mul_nonneg ((G.active.cut Prod.fst G.g u.2).nn e) (A.coeff t e).1
  apply le_trans _ (pile_le_sum (src := G.key L) (i := u) h)
  apply pile_le
  intro e he
  have k : G.g e.1 = u.2 := congrArg Prod.snd he
  have eq : w e = G.a e := if_pos k
  rw [eq]
  exact (G.value_le _ _ _).2

private theorem select (L : I → Block)
    (s : Size A.edges (fun e => L e.1) p.n)
    (P : Law (Equiv.Perm (I ⊕ Y)))
    (hP : ∀ i y, P.prob (fun σ => σ (.inl i) = .inr y) = G.frac i y) :
    ∃ x : Block × Color p → Equiv.Perm (I ⊕ Y), (∀ u, 0 < P.w (x u)) ∧
      ∀ t, ∑ e, G.value t e (x (G.key L e)) ≤ A.μ t + 7*p.ε := by
  let F := fun (t : T) (_ : Unit) => G.value t
  let M := fun (t : T) (_ : Unit) => ∑ e, P.avg (G.value t e)
  have b : Size A.edges (G.key L) p.n := s.refine Prod.fst (by intros; rfl)
  have hs : ∀ t j e σ, e ∉ A.tests.foot t → F t j e σ = 0 := by
    intro t j e σ h
    simp [F,value,A.not_foot t e h]
  have hM : ∀ t j, M t j ≤ 2 * 1 := by
    intro t j
    apply (G.value_total P hP t).trans
    have h : A.μ t ≤ 1 := A.total t
    linarith [p.he']
  have hz : p.d * (2/p.d) ≤ 2 * 1 := by rw [mul_div_cancel₀ _ p.dp.ne',mul_one]
  obtain ⟨x,hx,h⟩ := sample p A.tests (G.key L) b (fun _ => P) F (by simpa using p.hk)
    hs (fun _ => 2 / p.d) (fun _ => 1) M (fun _ _ _ _ => (G.value_le _ _ _).1)
    (fun t _ u σ => G.value_bound L t u σ) (fun _ _ => rfl) hM
    (fun _ => div_pos (by norm_num) p.dp) (fun _ => hz)
  refine ⟨x,hx,fun t => ?_⟩
  have v := (abs_le.mp (h t ())).2
  dsimp only [F,M] at v
  linarith only [v,G.value_total P hP t]

/-- The four-round conclusion, stated in edge notation. -/
theorem finish (L : I → Block) (R : Y → Block)
    (s : Size A.edges (fun e => L e.1) p.n)
    (h : ∀ e, A.x e ≠ 0 → L e.1 = R e.2)
    (groups : Nonempty (Grouped A Prod.fst Prod.snd)) :
    ∃ f : I → Y, Function.Injective f ∧ (∀ i, 0 < A.x (i,f i)) ∧
      ∀ t, ∑ i, A.c t (i,f i) ≤ A.μ t + 7*p.ε := by
  obtain ⟨G⟩ := groups
  obtain ⟨P,hP,hpos⟩ := matchingLaw G.frac G.fracNN G.fracRow G.fracCol
  obtain ⟨x,hx,cost⟩ := G.select L s P hP
  let u := fun i => (L i,G.g i)
  choose f hf hm using fun i => hpos (x (u i)) (hx (u i)) i
  have edge (i : I) := G.fracEdge i (f i) (hm i)
  have live (i : I) := (edge i).2
  have tag (i : I) : u i = (R (f i),G.h (f i)) :=
    Prod.ext (h _ (live i).ne') (G.compatible _ (by rw [(edge i).1]; norm_num))
  refine ⟨f,?_,live,fun t => ?_⟩
  · intro i j eq
    have e : u i = u j := by rw [tag i,tag j,eq]
    have k := hf i
    rw [e,eq] at k
    exact Sum.inl.inj ((x (u j)).injective (k.trans (hf j).symm))
  · apply le_trans _ (cost t)
    rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro i _
    apply le_trans _ (single_le_sum (fun y _ => (G.value_le t (i,y)
      (x (G.key L (i,y)))).1) (mem_univ (f i)))
    change A.c t (i,f i) ≤ G.value t (i,f i) (x (u i))
    simp [value,hf i,(edge i).1]

end Grouped
end
end TestRounding
