import LongRows

/-! Realize slots by two overlapping stretches of k suffixes. Deleting
the slots touching the two extreme labels costs at most two rows. -/
namespace LongChains.Tiling
open Finset BooleanExtensions SymmetricChains
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {a b N k M : ℕ} (T : Tiling N)

abbrev Jobs (k : ℕ) := Σ i : T.I, Fin (slots k (T.len i))
def value (x : T.Jobs k) (t : ℕ) := T.z x.1 (k*x.2.val + t)

theorem valid (hk : 0 < k) (x : T.Jobs k) (t : ℕ) (ht : t ≤ 2*k-2) :
    k*x.2.val+t < T.len x.1 := by
  have h := Nat.mul_le_mul_left k x.2.isLt
  rw [Nat.mul_succ] at h
  have q : k*slots k (T.len x.1) ≤ T.len x.1-(k-1) := Nat.mul_div_le _ _
  omega

theorem inc (hk : 0 < k) (x : T.Jobs k) (t u : ℕ) (le : t ≤ u) (hu : u ≤ 2*k-2) :
    T.value x t ⊆ T.value x u :=
  T.mono _ _ _ (Nat.add_le_add_left le _) (T.valid hk x u hu)

theorem distinct (hk : 0 < k) (x y : T.Jobs k) {t u : ℕ} (ht : t ≤ 2*k-2)
    (hu : u ≤ 2*k-2) (tu : t < u+k) (ut : u < t+k)
    (e : T.value x t = T.value y u) : x = y ∧ t = u := by
  obtain ⟨a,b⟩ := T.unique _ _ _ _ (T.valid hk x t ht) (T.valid hk y u hu) e
  have num : x.2.val = y.2.val := by
    rcases lt_trichotomy x.2.val y.2.val with h|h|h
    · have l := Nat.mul_le_mul_left k h
      rw [Nat.mul_succ] at l
      omega
    · exact h
    · have l := Nat.mul_le_mul_left k h
      rw [Nat.mul_succ] at l
      omega
  rw [num] at b
  refine ⟨?_,by omega⟩
  rcases x with ⟨i,j⟩
  rcases y with ⟨i',j'⟩
  dsimp only at a num
  subst i'
  exact congrArg (Sigma.mk i) (Fin.ext num)

def good (k : ℕ) := univ.filter fun x : T.Jobs k =>
  T.value x 0 ≠ ∅ ∧ T.value x (2*k-2) ≠ univ

theorem survive (hk : 0 < k) : T.count k ≤ (T.good k).card + 2 := by
  let U := univ.filter fun x : T.Jobs k => T.value x 0 = ∅
  let V := univ.filter fun x : T.Jobs k => T.value x (2*k-2) = univ
  have one (t : ℕ) (ht : t ≤ 2*k-2) (X : Cube N) :
      (univ.filter fun x : T.Jobs k => T.value x t = X).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact (T.distinct hk x y ht ht (by omega) (by omega)
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)).1
  have sub : univ ⊆ T.good k ∪ (U ∪ V) := by
    intro x _
    by_cases h : T.value x 0 = ∅
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    by_cases e : T.value x (2*k-2) = univ
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h,e⟩)
  have q := (card_le_card sub).trans (card_union_le _ _)
  have count : (univ : Finset (T.Jobs k)).card = T.count k := by
    simp [Jobs,Fintype.card_sigma,Tiling.count]
  rw [count] at q
  exact q.trans (Nat.add_le_add_left ((card_union_le _ _).trans
    (Nat.add_le_add (one _ (by omega) _) (one _ le_rfl _))) _)

def offset (j : Fin (2*k)) := if k ≤ j.val then j.val-1 else j.val

theorem offset_le (j : Fin (2*k)) : offset j ≤ 2*k-2 := by
  unfold offset
  split <;> omega

theorem offset_mono {i j : Fin (2*k)} (h : i ≤ j) : offset i ≤ offset j := by
  unfold offset
  split_ifs <;> omega

theorem pack (hn : 0 < N) (hk : 0 < k) (m : M ≤ (T.good k).card) :
    Standard N k M := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin M) ≤ Fintype.card (T.good k) by simpa)
  let job := fun i : Fin M => (f i).val
  let R : Rows N k M := {
    z := fun i j => T.value (job i) (offset j)
    mono := fun i _ _ h => T.inc hk _ _ _ (offset_mono h) (offset_le _)
  }
  refine ⟨R,R.inject hn ?_ ?_⟩
  · intro i j
    obtain ⟨l,u⟩ := (mem_filter.mp (f i).property).2
    constructor
    · intro e
      exact l (subset_empty.mp ((T.inc hk (job i) 0 _ (Nat.zero_le _) (offset_le j)).trans
        (subset_of_eq e)))
    · intro e
      apply u
      exact Subset.antisymm (subset_univ _) ((subset_of_eq e.symm).trans
        (T.inc hk (job i) _ _ (offset_le j) le_rfl))
  · intro i j i' j' h e
    simp only [flag,decide_eq_decide] at h
    have len : offset j < offset j' + k ∧ offset j' < offset j + k := by
      unfold offset
      split_ifs <;> omega
    obtain ⟨a,b⟩ := T.distinct hk (job i) (job i') (offset_le j) (offset_le j') len.1 len.2 e
    unfold offset at b
    exact ⟨f.injective (Subtype.ext a), Fin.ext (by split_ifs at b <;> omega)⟩

theorem lower (a b : ℕ) (hn : 0 < a+b) (hk : 0 < k) :
    ∃ M, Standard (a+b) k M ∧
      2^(a+b) ≤ k*M + (k-1)*width (a+b) + (k-1)^2*(width a*width b) + 2*k := by
  obtain ⟨T,bnd⟩ := tiling_exists a b hk
  have room := Nat.mul_le_mul_left k (T.survive hk)
  rw [mul_add,mul_comm k 2] at room
  exact ⟨_,T.pack hn hk le_rfl,by omega⟩

#print axioms lower
end
end LongChains.Tiling
