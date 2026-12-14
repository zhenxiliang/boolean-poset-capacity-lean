import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset

/-!
# Symmetric chains in a finite Boolean lattice

The product with a new bit gives a long chain through the old top and,
when the old chain has at least two points, a shorter chain. We count
the chains by the middle rank and delete the two extreme elements.
-/
namespace SymmetricChains
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {α : Type} {U : Finset α}

structure Partition (U : Finset α) where
  I : Type
  [finiteIndex : Fintype I]
  lo : I → ℕ
  len : I → ℕ
  z : I → ℕ → Finset α
  pos : ∀ i, 0 < len i
  symm : ∀ i, 2 * lo i + len i = U.card + 1
  small : ∀ i j, j < len i → z i j ⊆ U
  rank : ∀ i j, j < len i → (z i j).card = lo i + j
  mono : ∀ i j k, j ≤ k → k < len i → z i j ⊆ z i k
  unique : ∀ i j i' j', j < len i → j' < len i' → z i j = z i' j' → i = i' ∧ j = j'
  cover : ∀ X, X ⊆ U → ∃ i j, j < len i ∧ z i j = X

attribute [instance] Partition.finiteIndex

def start (α : Type) : Partition (∅ : Finset α) where
  I := Unit
  lo := fun _ => 0
  len := fun _ => 1
  z := fun _ _ => ∅
  pos := by simp
  symm := by simp
  small := by simp
  rank := by intro i j h; rw [card_empty]; omega
  mono := by simp
  unique := by
    intro i j i' j' hj hj' _
    exact ⟨Subsingleton.elim _ _,by omega⟩
  cover := by
    intro X h
    exact ⟨(),0,by decide,(subset_empty.mp h).symm⟩

def step [DecidableEq α] (D : Partition U) (a : α) (ha : a ∉ U) :
    Partition (insert a U) := by
  let J := {i : D.I // 1 < D.len i}
  let last := fun i => D.z i (D.len i - 1)
  let l : D.I ⊕ J → ℕ := Sum.elim (fun i => D.len i + 1) (fun i => D.len i.val - 1)
  let b : D.I ⊕ J → ℕ := Sum.elim D.lo (fun i => D.lo i.val + 1)
  let z : D.I ⊕ J → ℕ → Finset α := Sum.elim
    (fun i j => if j < D.len i then D.z i j else insert a (last i))
    (fun i j => insert a (D.z i.val j))
  have ok (i) : D.len i - 1 < D.len i := by have := D.pos i; omega
  have out (i j) (h : j < D.len i) : a ∉ D.z i j := fun e => ha (D.small i j h e)
  have cancel (i j i' j') (h : j < D.len i) (h' : j' < D.len i')
      (e : insert a (D.z i j) = insert a (D.z i' j')) : i = i' ∧ j = j' := by
    apply D.unique i j i' j' h h'
    simpa only [erase_insert (out i j h),erase_insert (out i' j' h')]
      using congrArg (fun X : Finset α => X.erase a) e
  have diff (i j) (h : j < D.len i) (X) : D.z i j ≠ insert a X :=
    fun e => out i j h (e.symm ▸ mem_insert_self _ _)
  refine { I := D.I ⊕ J, lo := b, len := l, z := z, pos := ?_, symm := ?_,
           small := ?_, rank := ?_, mono := ?_, unique := ?_, cover := ?_ }
  · rintro (i|i) <;> simp only [l,Sum.elim_inl,Sum.elim_inr]
    · omega
    · have := i.property; omega
  · rw [card_insert_of_not_mem ha]
    rintro (i|i) <;> simp only [l,b,Sum.elim_inl,Sum.elim_inr]
    · have := D.symm i; omega
    · have := D.symm i.val; have := i.property; omega
  · rintro (i|i) j hj <;> simp only [l,z,Sum.elim_inl,Sum.elim_inr] at *
    · split
      · exact (D.small _ _ (by assumption)).trans (subset_insert _ _)
      · exact insert_subset_insert _ (D.small _ _ (ok _))
    · exact insert_subset_insert _ (D.small _ _ (by omega))
  · rintro (i|i) j hj <;> simp only [l,b,z,Sum.elim_inl,Sum.elim_inr,last] at hj ⊢
    · split
      · exact D.rank _ _ (by assumption)
      · rw [card_insert_of_not_mem (out _ _ (ok i)),D.rank _ _ (ok i)]
        have := D.pos i
        omega
    · have h : j < D.len i.val := by omega
      rw [card_insert_of_not_mem (out _ _ h),D.rank _ _ h]
      omega
  · rintro (i|i) j k hj hk <;> simp only [l,z,Sum.elim_inl,Sum.elim_inr,last] at hk ⊢
    · by_cases h : k < D.len i
      · rw [if_pos h,if_pos (hj.trans_lt h)]
        exact D.mono _ _ _ hj h
      · rw [if_neg h]
        split
        · exact (D.mono _ _ _ (by omega) (ok i)).trans (subset_insert _ _)
        · exact Subset.rfl
    · exact insert_subset_insert _ (D.mono _ _ _ hj (by omega))
  · rintro (i|i) j (i'|i') j' hj hj' e <;>
      simp only [l,z,Sum.elim_inl,Sum.elim_inr,last] at hj hj' e
    · split at e <;> split at e
      · obtain ⟨rfl,rfl⟩ := D.unique _ _ _ _ (by assumption) (by assumption) e
        exact ⟨rfl,rfl⟩
      · exact (diff _ _ (by assumption) _ e).elim
      · exact (diff _ _ (by assumption) _ e.symm).elim
      · obtain ⟨rfl,_⟩ := cancel _ _ _ _ (ok i) (ok i') e
        exact ⟨rfl,by omega⟩
    · split at e
      · exact (diff _ _ (by assumption) _ e).elim
      · obtain ⟨rfl,h⟩ := cancel _ _ _ _ (ok i) (by omega) e
        omega
    · split at e
      · exact (diff _ _ (by assumption) _ e.symm).elim
      · obtain ⟨h,q⟩ := cancel _ _ _ _ (by omega) (ok i') e
        subst i'
        omega
    · obtain ⟨h,rfl⟩ := cancel _ _ _ _ (by omega) (by omega) e
      exact ⟨congrArg Sum.inr (Subtype.ext h),rfl⟩
  · intro X h
    by_cases hx : a ∈ X
    · have sub : X.erase a ⊆ U := by
        intro x h'
        obtain ⟨ne,mem⟩ := mem_erase.mp h'
        exact (mem_insert.mp (h mem)).resolve_left ne
      obtain ⟨i,j,hj,eq⟩ := D.cover _ sub
      have e : insert a (D.z i j) = X := by rw [eq,insert_erase hx]
      by_cases t : j = D.len i - 1
      · refine ⟨.inl i,D.len i,by simp [l],?_⟩
        simpa [z,last,t] using e
      · exact ⟨.inr ⟨i,by omega⟩,j,by simp only [l,Sum.elim_inr]; omega,e⟩
    · obtain ⟨i,j,hj,eq⟩ := D.cover X (by
        intro x h'
        exact (mem_insert.mp (h h')).resolve_left (fun e => hx (e ▸ h')))
      exact ⟨.inl i,j,by simp only [l,Sum.elim_inl]; omega,by simp [z,hj,eq]⟩

theorem exists_partition (U : Finset α) : Nonempty (Partition U) := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨start _⟩
  | insert a U ha ih => exact ⟨step ih.some a ha⟩

theorem Partition.count (D : Partition U) :
    Fintype.card D.I = U.card.choose (U.card/2) := by
  let j := fun i => U.card/2 - D.lo i
  have ok (i) : j i < D.len i ∧ D.lo i + j i = U.card/2 := by
    have := D.pos i
    have := D.symm i
    dsimp [j]
    omega
  rw [← card_univ,← card_powersetCard]
  apply card_bij (fun i _ => D.z i (j i))
  · intro i _
    exact mem_powersetCard.mpr ⟨D.small _ _ (ok i).1,
      (D.rank _ _ (ok i).1).trans (ok i).2⟩
  · intro i _ i' _ e
    exact (D.unique _ _ _ _ (ok i).1 (ok i').1 e).1
  · intro X hX
    obtain ⟨hX,h⟩ := mem_powersetCard.mp hX
    obtain ⟨i,k,hk,rfl⟩ := D.cover _ hX
    have := D.rank _ _ hk
    have e : j i = k := by have := (ok i).2; omega
    exact ⟨i,mem_univ _,by rw [e]⟩

/-- A convenient count for chains reindexed on finite intervals. -/
theorem sum_lengths {I : Type} [Fintype I] (l : I → ℕ) (z : I → ℕ → Finset α)
    (T : Finset (Finset α)) (inside : ∀ i j, j < l i → z i j ∈ T)
    (unique : ∀ i j i' j', j < l i → j' < l i' → z i j = z i' j' → i = i' ∧ j = j')
    (cover : ∀ X ∈ T, ∃ i j, j < l i ∧ z i j = X) : ∑ i, l i = T.card := by
  have size : (univ : Finset (Σ i, Fin (l i))).card = ∑ i, l i := by
    simp [Fintype.card_sigma]
  rw [← size]
  apply card_bij (fun a _ => z a.1 a.2.val)
  · intro a _
    exact inside _ _ a.2.isLt
  · rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ e
    obtain ⟨rfl,h⟩ := unique _ _ _ _ j.isLt j'.isLt e
    exact congrArg (Sigma.mk i) (Fin.ext h)
  · intro X h
    obtain ⟨i,j,hj,rfl⟩ := cover _ h
    exact ⟨⟨i,j,hj⟩,mem_univ _,rfl⟩

/-- After deleting both extremes the width is unchanged for m ≥ 2.
All chains have odd length if m is even, and even length otherwise. -/
theorem interior (m : ℕ) (hm : 2 ≤ m) :
    ∃ (length : Fin (m.choose (m/2)) → ℕ)
      (z : Fin (m.choose (m/2)) → ℕ → Finset (Fin m)),
      (∑ i, length i) + 2 = 2^m ∧
      (∀ i j, j < length i → z i j ≠ ∅ ∧ z i j ≠ univ) ∧
      (∀ i j k, j < k → k < length i → z i j ⊂ z i k) ∧
      (∀ i j i' j', j < length i → j' < length i' → z i j = z i' j' → i = i' ∧ j = j') ∧
      (∀ i, 0 < length i ∧ (length i + m) % 2 = 1) := by
  let U : Finset (Fin m) := univ
  have size : U.card = m := by simp [U]
  obtain ⟨D⟩ := exists_partition U
  let I := Fin (m.choose (m/2))
  let e : I ≃ D.I := (Fintype.equivFinOfCardEq (D.count.trans (by rw [size]))).symm
  let off : I → ℕ := fun i => if D.lo (e i) = 0 then 1 else 0
  let l : I → ℕ := fun i => D.len (e i) - 2 * off i
  let z := fun i j => D.z (e i) (j + off i)
  have spec (i) : 0 < l i ∧ (l i + m) % 2 = 1 ∧ l i + 2 * off i = D.len (e i) := by
    have := D.symm (e i)
    have := D.pos (e i)
    dsimp [l,off]
    split <;> omega
  have ok (i j) (hj : j < l i) : j + off i < D.len (e i) := by
    have := (spec i).2.2
    omega
  have rank (i j) (hj : j < l i) :
      (z i j).card = D.lo (e i) + (j + off i) := D.rank _ _ (ok i j hj)
  have inside (i j) (hj : j < l i) : z i j ≠ ∅ ∧ z i j ≠ U := by
    have := D.symm (e i)
    have a := (spec i).2.2
    have b := rank i j hj
    have c : 0 < D.lo (e i) + off i := by dsimp [off]; split <;> omega
    constructor
    · intro h; rw [h,card_empty] at b; omega
    · intro h; rw [h] at b; omega
  have unique (i j i' j') (hj : j < l i) (hj' : j' < l i') (h : z i j = z i' j') :
      i = i' ∧ j = j' := by
    obtain ⟨u,v⟩ := D.unique _ _ _ _ (ok i j hj) (ok i' j' hj') h
    obtain rfl := e.injective u
    exact ⟨rfl,by omega⟩
  refine ⟨l,z,?_,inside,?_,unique,fun i => ⟨(spec i).1,(spec i).2.1⟩⟩
  · let T := (U.powerset.erase ∅).erase U
    have top : U ∈ U.powerset.erase ∅ :=
      mem_erase.mpr ⟨fun h => by rw [h,card_empty] at size; omega,mem_powerset.mpr Subset.rfl⟩
    have bottom : ∅ ∈ U.powerset := mem_powerset.mpr (empty_subset _)
    have cnt : T.card + 2 = 2^m := by
      have t := card_pos.mpr (show (U.powerset.erase ∅).Nonempty from ⟨_,top⟩)
      dsimp [T]
      rw [card_erase_of_mem top,card_erase_of_mem bottom,card_powerset,size]
      rw [card_erase_of_mem bottom,card_powerset,size] at t
      omega
    rw [sum_lengths l z T _ unique _,cnt]
    · intro i j hj
      exact mem_erase.mpr ⟨(inside i j hj).2,mem_erase.mpr
        ⟨(inside i j hj).1,mem_powerset.mpr (D.small _ _ (ok i j hj))⟩⟩
    · intro X hX
      obtain ⟨hi,h⟩ := mem_erase.mp hX
      obtain ⟨lo,h⟩ := mem_erase.mp h
      have pos : X.card ≠ 0 := fun w => lo (card_eq_zero.mp w)
      have less := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp h,hi⟩)
      obtain ⟨i',j,hj,rfl⟩ := D.cover _ (mem_powerset.mp h)
      obtain ⟨i,rfl⟩ := e.surjective i'
      have := D.rank _ _ hj
      have := D.symm (e i)
      have a := (spec i).2.2
      have b : off i ≤ j ∧ j - off i < l i := by
        dsimp [off] at a ⊢
        split at a <;> split <;> omega
      exact ⟨i,j - off i,b.2,by simp only [z,Nat.sub_add_cancel b.1]⟩
  · intro i j k hj hk
    apply Finset.ssubset_iff_subset_ne.mpr
    exact ⟨D.mono _ _ _ (Nat.add_le_add_right hj.le _) (ok i k hk),
      fun h => hj.ne (unique _ _ _ _ (hj.trans hk) hk h).2⟩

#print axioms exists_partition
#print axioms Partition.count
#print axioms interior
end
end SymmetricChains
