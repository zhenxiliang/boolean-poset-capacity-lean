import TenStitchAPI
import Mathlib.Data.Finset.Sum

/-!
# Hall matching with a real-valued deficit

We add floor(d) dummy targets. Keeping the real hits produces a subset
of the next row with an injective predecessor map. This allows the
next matching to be restricted to paths already built.
-/
namespace Slots
open BooleanExtensions Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
variable {N : ℕ} {S T : Finset (Cube N)} {d : ℝ}

theorem Defect.restrict (h : Defect S T d) {R : Finset (Cube N)} (le : R ⊆ S) :
    Defect R T d := fun X sub => h X (sub.trans le)

theorem Defect.matching (h : Defect S T d) (p : 0 ≤ d) :
    ∃ (U : Finset (Cube N)) (prev : Cube N → Cube N), U ⊆ T ∧
      (S.card : ℝ) ≤ U.card + d ∧ Set.InjOn prev U ∧
      ∀ y ∈ U, prev y ∈ S ∧ prev y ⊆ y := by
  let D := (univ : Finset (Fin ⌊d⌋₊))
  let A (x : S) := (T.filter (fun y => x.val ⊆ y)).disjSum D
  have hall (L : Finset S) : L.card ≤ (L.biUnion A).card := by
    by_cases ne : L.Nonempty
    · let R := L.image Subtype.val
      have r : R ⊆ S := image_subset_iff.mpr (fun x _ => x.property)
      have rc : R.card = L.card := card_image_of_injective _ Subtype.val_injective
      have b := h R r
      have diff : R.card - (reach R T).card ≤ ⌊d⌋₊ := by
        rw [Nat.le_floor_iff p]
        by_cases e : (reach R T).card ≤ R.card
        · rw [Nat.cast_sub e]; linarith
        rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
        exact p
      have sub : (reach R T).disjSum D ⊆ L.biUnion A := by
        intro x hx
        rcases mem_disjSum.mp hx with ⟨y,hy,rfl⟩|⟨j,hj,rfl⟩
        · obtain ⟨ty,z,hz,le⟩ := mem_filter.mp hy
          obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
          exact mem_biUnion.mpr ⟨v,hv,inl_mem_disjSum.mpr (mem_filter.mpr ⟨ty,le⟩)⟩
        obtain ⟨v,hv⟩ := ne
        exact mem_biUnion.mpr ⟨v,hv,inr_mem_disjSum.mpr hj⟩
      have dc : D.card = ⌊d⌋₊ := card_fin _
      apply le_trans _ (card_le_card sub)
      rw [card_disjSum,dc]
      omega
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  let U := T.filter (fun y => ∃ x : S, f x = .inl y)
  have im : univ.image f ⊆ U.disjSum D := by
    apply image_subset_iff.mpr
    intro x _
    have a := mem x
    cases e : f x with
    | inl y =>
      rw [e] at a
      exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨(mem_filter.mp
        (inl_mem_disjSum.mp a)).1,x,e⟩)
    | inr j => exact inr_mem_disjSum.mpr (mem_univ _)
  let prev : Cube N → Cube N := fun y =>
    if a : ∃ x : S, f x = .inl y then (Classical.choose a).val else ∅
  have link (y) (hy : y ∈ U) : ∃ x : S, prev y = x.val ∧ f x = .inl y := by
    have a := (mem_filter.mp hy).2
    exact ⟨Classical.choose a,dif_pos a,Classical.choose_spec a⟩
  refine ⟨U,prev,filter_subset _ _,?_,?_,?_⟩
  · have c := card_le_card im
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,card_disjSum,
      show D.card = ⌊d⌋₊ from card_fin _] at c
    exact (Nat.cast_le.mpr c).trans (by rw [Nat.cast_add]; linarith [Nat.floor_le p])
  · intro y hy z hz e
    obtain ⟨x,ex,fx⟩ := link y hy
    obtain ⟨v,ev,fv⟩ := link z hz
    have eq : x = v := Subtype.ext (ex.symm.trans (e.trans ev))
    exact Sum.inl.inj (fx.symm.trans ((congrArg f eq).trans fv))
  intro y hy
  obtain ⟨x,ex,fx⟩ := link y hy
  have a := mem x
  rw [fx] at a
  rw [ex]
  exact ⟨x.property,(mem_filter.mp (inl_mem_disjSum.mp a)).2⟩

#print axioms Defect.matching
end
end Slots
