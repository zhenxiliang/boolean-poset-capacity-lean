import BlocksSparse

/-! Iterated elimination of tests.  Each row keeps one of its original options.
There is no factor counting rows or tests in the additive error. -/
open Finset
open scoped Classical
noncomputable section
namespace Blocks
set_option maxHeartbeats 1300000

variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]

def activePairs (x : I → J → ℝ) :=
  univ.filter fun p : I × J => 0 < x p.1 p.2

omit [Fintype V] in
theorem active_sparse (u : I → J → V → ℝ) (T : Finset V)
    (x : I → J → ℝ) (hx : Stochastic x) :
    ∃ y, Stochastic y ∧ refines y x ∧ (∀ v ∈ T, load u y v = load u x v) ∧
      (activePairs y).card ≤ Fintype.card I + T.card := by
  let a : I × J → I ⊕ T → ℝ := fun p =>
    Sum.elim (fun i => if i = p.1 then 1 else 0) (fun v => u p.1 p.2 v.val)
  obtain ⟨b,nonneg,sub,e,c⟩ := sparse_vec a (fun p => x p.1 p.2) (fun p => hx.1 _ _)
  let y : I → J → ℝ := fun i j => b (i,j)
  have row (i : I) : ∑ j, y i j = 1 := by
    have z := e (.inl i)
    simp only [Fintype.sum_prod_type,a,Sum.elim_inl,mul_ite,mul_one,mul_zero,
      ← ite_sum_zero,sum_ite_eq,mem_univ,ite_true,hx.2] at z
    rw [sum_comm] at z
    simpa only [sum_ite_eq,mem_univ,ite_true] using z
  refine ⟨y,⟨fun i j => nonneg (i,j),row⟩,fun i j => sub (i,j),?_,?_⟩
  · intro v hv
    simpa only [load,y,Fintype.sum_prod_type,a,Sum.elim_inr] using e (.inr ⟨v,hv⟩)
  · rw [Fintype.card_sum,Fintype.card_coe] at c
    exact c

def ceilingLoad (u : I → J → V → ℝ) (x : I → J → ℝ) (v : V) : ℝ :=
  ∑ p ∈ activePairs x, u p.1 p.2 v

omit [Fintype V] in
theorem finitary_load (u : I → J → V → ℝ) (y : I → J → ℝ) (hy : Stochastic y)
    (v : V) :
    load u y v = ∑ p ∈ activePairs y, y p.1 p.2 * u p.1 p.2 v := by
  unfold activePairs
  rw [sum_filter_of_ne, Fintype.sum_prod_type]
  · rfl
  intro p _ h
  exact lt_of_le_of_ne (hy.1 _ _) (fun e => h (by rw [← e,zero_mul]))

theorem low_charge (u : I → J → V → ℝ) (T : Finset V) (hne : T.Nonempty)
    (h : ℝ) (hh : 0 ≤ h) (hu : ∀ i j v, 0 ≤ u i j v)
    (mass : ∀ i j, ∑ v, u i j v ≤ h)
    (y : I → J → ℝ) (hy : Stochastic y)
    (supp : (activePairs y).card ≤ Fintype.card I + T.card) :
    ∃ v ∈ T, ceilingLoad u y v ≤ load u y v + h := by
  let S := activePairs y
  have size : (S.card : ℝ) ≤ Fintype.card I + (T.card : ℝ) := by exact_mod_cast supp
  have total : ∑ p ∈ S, y p.1 p.2 = (Fintype.card I : ℝ) := by
    unfold S activePairs
    rw [sum_filter_of_ne, Fintype.sum_prod_type]
    · simp [hy.2]
    intro p _ hp
    exact lt_of_le_of_ne (hy.1 _ _) (Ne.symm hp)
  have cost : ∑ p ∈ S, (1 - y p.1 p.2) ≤ (T.card : ℝ) := by
    rw [sum_sub_distrib,total,sum_const,nsmul_eq_mul,mul_one]
    linarith
  have row (i : I) (j : J) : y i j ≤ 1 := by
    rw [← hy.2 i]
    exact single_le_sum (fun a _ => hy.1 i a) (mem_univ j)
  have test (v : V) : ceilingLoad u y v - load u y v =
      ∑ p ∈ S, (1 - y p.1 p.2) * u p.1 p.2 v := by
    rw [finitary_load u y hy,ceilingLoad,← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by rw [sub_mul,one_mul]
  have all : ∑ v ∈ T, (ceilingLoad u y v - load u y v) ≤ ∑ _v ∈ T, h := by
    simp only [test]
    rw [sum_comm,sum_const,nsmul_eq_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right cost hh)
    rw [sum_mul]
    apply sum_le_sum
    intro p _
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (row _ _))
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun v _ _ => hu _ _ v)).trans
      (mass _ _)
  by_contra! bad
  exact (not_lt_of_ge all) (sum_lt_sum_of_nonempty hne (fun v hv => by linarith [bad v hv]))

theorem float_on (u : I → J → V → ℝ) (h : ℝ) (hh : 0 ≤ h)
    (hu : ∀ i j v, 0 ≤ u i j v) (mass : ∀ i j, ∑ v, u i j v ≤ h)
    (T : Finset V) (x : I → J → ℝ) (hx : Stochastic x) :
    ∃ f : I → J, (∀ i, 0 < x i (f i)) ∧ ∀ v ∈ T, ∑ i, u i (f i) v ≤ load u x v + h := by
  induction T using Finset.strongInductionOn generalizing x with
  | _ T ih =>
    by_cases non : T.Nonempty
    · obtain ⟨y,hy,sub,eq,c⟩ := active_sparse u T x hx
      obtain ⟨v,hv,hv'⟩ := low_charge u T non h hh hu mass y hy c
      obtain ⟨f,hf,bound⟩ := ih (T.erase v) (erase_ssubset hv) y hy
      refine ⟨f, fun i => sub _ _ (hf i), ?_⟩
      intro w hw
      rw [← eq w hw]
      by_cases e : w = v
      · subst w
        apply le_trans _ hv'
        let key (i : I) : I × J := (i,f i)
        have inj : Function.Injective key := fun _ _ e => congrArg Prod.fst e
        have inc : univ.image key ⊆ activePairs y := by
          intro z hz
          obtain ⟨i,_,rfl⟩ := mem_image.mp hz
          exact mem_filter.mpr ⟨mem_univ _,hf i⟩
        have b := sum_le_sum_of_subset_of_nonneg (f := fun p => u p.1 p.2 v) inc
          (fun p _ _ => hu _ _ v)
        rw [sum_image inj.injOn] at b
        exact b
      · exact bound w (mem_erase.mpr ⟨e,hw⟩)
    · have ex (i : I) : ∃ j, 0 < x i j := by
        obtain ⟨j,_,nz⟩ := exists_ne_zero_of_sum_ne_zero
          (show ∑ j, x i j ≠ 0 by rw [hx.2]; exact one_ne_zero)
        exact ⟨j,lt_of_le_of_ne (hx.1 _ _) (Ne.symm nz)⟩
      choose f hf using ex
      exact ⟨f,hf,fun v hv => (non ⟨v,hv⟩).elim⟩

theorem float (u : I → J → V → ℝ) (h : ℝ) (hh : 0 ≤ h)
    (hu : ∀ i j v, 0 ≤ u i j v) (mass : ∀ i j, ∑ v, u i j v ≤ h)
    (x : I → J → ℝ) (hx : Stochastic x) :
    ∃ f : I → J, (∀ i, 0 < x i (f i)) ∧ ∀ v, ∑ i, u i (f i) v ≤ load u x v + h := by
  obtain ⟨f,hf,b⟩ := float_on u h hh hu mass univ x hx
  exact ⟨f,hf,fun v => b v (mem_univ _)⟩

end Blocks
