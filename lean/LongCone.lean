import BlocksLP

/-!
# Common coordinates in prefix schemes and in actual embeddings
GPT、甄喜亮、胡涵

An upper cone above a skeleton point is confined to a subcube. Both the
weighted LP count and the deletion of common bits use the same coordinate
splitting. The loss of prefix columns is independent of the number of rows.
-/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

namespace BooleanExtensions
variable {P : Type} [PartialOrder P] {a n t : ℕ}

/-- Choose exactly a coordinates inside U and put them first. -/
theorem common_split (U : Cube n) (hu : a ≤ U.card) (hn : n = a + t) :
    ∃ e : Fin a ⊕ Fin t ≃ Fin n, ∀ X : Cube n, U ⊆ X →
      (split e X).1 = univ := by
  obtain ⟨K,hk,size⟩ := exists_subset_card_eq hu
  let p : K ≃ Fin a := Fintype.equivFinOfCardEq (by simp [size])
  let q : {x : Fin n // x ∉ K} ≃ Fin t :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl]; simp [size,hn])
  let e := (Equiv.sumCongr p.symm q.symm).trans (Equiv.sumCompl (· ∈ K))
  refine ⟨e,?_⟩
  intro X hx
  apply eq_univ_iff_forall.mpr
  intro i
  exact (take_mem (fun a => e (.inl a)) X i).mpr (hx (hk (p.symm i).property))

/-- A bound for the true minimum dimension follows from non-embeddability. -/
theorem dim_gt_of_no_code [Fintype P] (hn : ¬ Admits P n) : n < dim P := by
  by_contra! h
  obtain ⟨g,hg⟩ := dim_spec (P:=P)
  let e := Fin.castLEEmb h
  exact hn ⟨fun x => (g x).map e,
    (map_injective e).comp hg.1,fun _ _ xy => map_subset_map.mpr (hg.2 xy)⟩

end BooleanExtensions

namespace Blocks
variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I]
variable {A : Set P} {idx : A → I} {a r : ℕ} {g : P → Cube r}
variable {w : I → (P → Cube r) → ℝ} {L : ℝ}

/-- Count every outside point and the indicated skeleton subset in the
    columns that contain a chosen set of common coordinates. -/
theorem Feasible.cone_lower (hf : Feasible idx g w L)
    {u : P} (hu : u ∉ A) (bits : a ≤ (g u).card)
    (ha : ∀ x : A, u ≤ x.val) (S : Finset P)
    (hs : ∀ z ∈ S, z ∉ A ∧ u ≤ z) :
    2^a * ((S.card : ℝ) + Fintype.card A) ≤ 2^r * L := by
  have ar : a ≤ r := bits.trans (by simpa using card_le_univ (g u))
  obtain ⟨e,he⟩ := common_split (g u) bits (show r = a+(r-a) by omega)
  let T := univ.filter fun X : Cube r => (BooleanExtensions.split e X).1 = univ
  have mem (X : Cube r) (hX : g u ⊆ X) : X ∈ T :=
    mem_filter.mpr ⟨mem_univ _, he X hX⟩
  have ct : T.card = 2^(r-a) := by
    have eq : T.card = (({univ} : Finset (Cube a)) ×ˢ (univ : Finset (Cube (r-a)))).card := by
      apply card_equiv (BooleanExtensions.split e)
      intro X
      simp only [T,mem_filter,mem_product,mem_univ,mem_singleton,true_and,and_true]
    simp [eq,Cube]
  have ld : ∑ v ∈ T, load (demand idx) w v = Fintype.card A := by
    rw [← total_demand idx w hf.prob]
    apply sum_subset (subset_univ _)
    intro v _ hv
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro f _
    rcases (hf.prob.1 i f).eq_or_lt with h|h
    · rw [← h,zero_mul]
    obtain ⟨mono,fix⟩ := hf.valid i f h
    have emp : (univ.filter fun x : A => idx x = i ∧ f x.val = v) = ∅ := by
      ext x
      simp only [not_mem_empty,iff_false]
      intro hx
      apply hv
      rw [← (mem_filter.mp hx).2.2]
      apply mem
      rw [← fix u hu]
      exact mono (ha x)
    simp [demand,emp]
  have occ : (S.card : ℝ) ≤ ∑ v ∈ T, occupied A g v := by
    unfold occupied
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, Nat.cast_le]
    apply card_le_card
    intro z hz
    obtain ⟨out,le⟩ := hs z hz
    exact mem_filter.mpr ⟨(mem_sk _ _).mpr out,mem _ (hf.key.2 hu out le)⟩
  have bound := sum_le_sum (s := T) (fun v _ => hf.bound v)
  rw [sum_add_distrib,ld,sum_const,nsmul_eq_mul,ct,Nat.cast_pow,Nat.cast_ofNat] at bound
  calc
    _ ≤ 2^a * (2^(r-a) * L) := mul_le_mul_of_nonneg_left
      ((add_le_add occ le_rfl).trans bound) (by positivity)
    _ = _ := by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le ar]

#print axioms Feasible.cone_lower
#print axioms BooleanExtensions.dim_gt_of_no_code
end Blocks
end
