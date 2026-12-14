import ProbLast

/-! The many-test bipartite matching lemma, §2 of parallel/rounding.md. -/
namespace TestRounding
open Finset
open scoped Classical
noncomputable section

/-- A matching simultaneously controlling all tests, with no bound on the
number of blocks or the number of tests. Coefficients on absent edges are
allowed and do not affect the conclusion. -/
theorem matching {I Y T Block : Type} [Fintype I] [Fintype Y] [Fintype T] [Fintype Block]
    {m : ℕ} (hm : 8 ≤ m) (L : I → Block) (R : Y → Block)
    (x : I → Y → ℝ) (c : T → I → Y → ℝ)
    (hL : ∀ b, (univ.filter (fun i => L i = b)).card ≤ 2^m)
    (hR : ∀ b, (univ.filter (fun y => R y = b)).card ≤ 2^m)
    (block : ∀ i y, x i y ≠ 0 → L i = R y)
    (hx : ∀ i y, x i y = 0 ∨ (1 / (2:ℝ)^m ≤ x i y ∧ x i y ≤ 1 / (m:ℝ)^24))
    (hl : ∀ i, ∑ y, x i y = 1)
    (hr : ∀ y, ∑ i, x i y ≤ 1 - 4 / (m:ℝ)^2)
    (hc : ∀ t i y, c t i y = 0 ∨ (1 / (2:ℝ)^m ≤ c t i y ∧ c t i y ≤ 1 / (m:ℝ)^24))
    (hs : ∀ i y, (univ.filter (fun t => c t i y ≠ 0)).card ≤ 2^(2*m))
    (hμ : ∀ t, ∑ i, ∑ y, x i y * c t i y ≤ 1) :
    ∃ f : I → Y, Function.Injective f ∧ (∀ i, 0 < x i (f i)) ∧
      ∀ t, ∑ i, c t i (f i) ≤ (∑ i, ∑ y, x i y * c t i y) + 7 / (m:ℝ)^2 := by
  let p := scale m hm
  let w : I × Y → ℝ := fun e => x e.1 e.2
  let C : T → I × Y → ℝ := fun t e => if w e = 0 then 0 else c t e.1 e.2
  have n : p.n = 2^(2*m) := by change (2^m)^2 = _; rw [Nat.mul_comm,pow_mul]
  have lo : 0 < 1 / (2:ℝ)^m := by positivity
  have hi : 0 < 1 / (m:ℝ)^24 := one_div_pos.mpr p.Dp
  have nn (e : I × Y) : 0 ≤ w e := by
    rcases hx e.1 e.2 with k|k
    · exact k.ge
    · exact lo.le.trans k.1
  have cap (e : I × Y) : w e ≤ 1 / p.D := by
    rcases hx e.1 e.2 with k|k
    · exact k.le.trans hi.le
    · exact k.2
  have coef (t : T) (e : I × Y) : 0 ≤ C t e ∧ C t e ≤ 1 / p.D := by
    unfold C
    split
    · exact ⟨le_rfl,hi.le⟩
    rcases hc t e.1 e.2 with k|k
    · exact ⟨k.ge,k.le.trans hi.le⟩
    · exact ⟨lo.le.trans k.1,k.2⟩
  have nz (t : T) (e : I × Y) (k : C t e ≠ 0) : w e ≠ 0 ∧ c t e.1 e.2 ≠ 0 := by
    constructor
    · intro z; exact k (if_pos z)
    · intro z; exact k (by simp [C,z])
  have floor (t : T) (e : I × Y) (k : C t e ≠ 0) : 1 / (p.n:ℝ) ≤ w e * C t e := by
    obtain ⟨he,hc'⟩ := nz t e k
    have a := ((hx _ _).resolve_left he).1
    have b := ((hc t _ _).resolve_left hc').1
    unfold C; rw [if_neg he]
    have eq : 1 / (p.n:ℝ) = 1 / (2:ℝ)^m * (1 / (2:ℝ)^m) := by
      change 1 / (((2^m)^2:ℕ):ℝ) = _
      push_cast
      rw [div_mul_div_comm,one_mul,sq]
    rw [eq]
    exact mul_le_mul a b lo.le (nn e)
  have spread (e : I × Y) : (univ.filter fun t => C t e ≠ 0).card ≤ p.n := by
    rw [n]
    refine (card_le_card ?_).trans (hs e.1 e.2)
    exact monotone_filter_right _ fun t ht => (nz t e ht).2
  have eq (t : T) : mass w (C t) = ∑ i, ∑ y, x i y * c t i y := by
    rw [mass,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro y _
    by_cases h : x i y = 0 <;> simp [w,C,h]
  let A : Graph p (I × Y) T :=
    ⟨w,C,nn,cap,coef,floor,spread,fun t => (eq t).trans_le (hμ t)⟩
  have be (e : I × Y) (he : e ∈ A.edges) : L e.1 = R e.2 :=
    block _ _ (mem_filter.mp he).2
  have size : Size A.edges (fun e => L e.1) p.n := by
    intro b
    let s := univ.filter fun i => L i = b
    let u := univ.filter fun y => R y = b
    have sub : loads A.edges (fun e => L e.1) b ⊆ s ×ˢ u := by
      intro e h
      obtain ⟨he,k⟩ := mem_filter.mp h
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,k⟩,
        mem_filter.mpr ⟨mem_univ _,(be e he).symm.trans k⟩⟩
    apply (card_le_card sub).trans
    change (s ×ˢ u).card ≤ (2^m)^2
    rw [card_product,sq]
    exact Nat.mul_le_mul (hL b) (hR b)
  have lhs (i : I) : pile Prod.fst i A.x = 1 := by rw [rowSum]; exact hl i
  have rhs (y : Y) : pile Prod.snd y A.x ≤ 1 - 4*p.ε := by
    rw [colSum]
    change ∑ i, x i y ≤ 1 - 4*(1/(m:ℝ)^2)
    rw [←mul_div_assoc,mul_one]
    exact hr y
  have groups := grouped A Prod.fst Prod.snd (size.refine L (by intros; rfl))
    (size.refine R (fun e he => (be e he).symm)) (fun _ _ => Prod.ext) lhs rhs
  obtain ⟨f,hf,live,cost⟩ := Grouped.finish L R size (fun _ k => block _ _ k) groups
  refine ⟨f,hf,live,fun t => ?_⟩
  have mueq : A.μ t = ∑ i, ∑ y, x i y * c t i y := eq t
  have eps : 7*p.ε = 7 / (m:ℝ)^2 := by
    change 7 * (1/(m:ℝ)^2) = _
    rw [←mul_div_assoc,mul_one]
  rw [←mueq,←eps]
  refine le_trans (le_of_eq ?_) (cost t)
  apply sum_congr rfl
  intro i _
  exact (if_neg (show w (i,f i) ≠ 0 from (live i).ne')).symm

#print axioms matching

end
end TestRounding
