import OrdPrefix
import Mathlib.Data.Sum.Order

/-!
# Prepending a chain to a poset with a least point
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {m n r h : ℕ}

abbrev Head (r : ℕ) (P : Type) := Fin r ⊕ₗ P

omit [PartialOrder P] in
@[simp] theorem card_head [Fintype P] : Fintype.card (Head r P) = r + Fintype.card P := by
  rw [Fintype.card_lex,Fintype.card_sum,Fintype.card_fin]

theorem head_chain (r : ℕ) (c : HasChain P h) : HasChain (Head r P) (r+h) := by
  obtain ⟨f,hf⟩ := c
  let u : Fin (r+h) → Head r P := fun i =>
    if hi : i.val < r then toLex (.inl ⟨i.val,hi⟩)
    else toLex (.inr (f ⟨i.val-r,by omega⟩))
  refine ⟨u,?_⟩
  intro x y lt
  unfold u
  split <;> split
  · exact Sum.Lex.inl lt
  · exact Sum.Lex.sep _ _
  · omega
  exact Sum.Lex.inr (hf (by simp only [Fin.lt_def]; omega))

theorem head_into (r : ℕ) {w : P} (hw : ∀ x, w ≤ x) (f : Into P Q) :
    Into (Head r P) (Cube r × Q) := by
  obtain ⟨f,fi,fm⟩ := f
  let g : Head r P → Cube r × Q := fun x =>
    match ofLex x with
    | .inl i => (first r i.val,f w)
    | .inr z => (univ,f z)
  have ne (i : Fin r) : first r i.val ≠ univ := by
    intro eq
    have c := congrArg Finset.card eq
    rw [card_first i.isLt.le,card_fin] at c
    omega
  refine ⟨g,?_,?_⟩
  · intro x y e
    obtain ⟨i|x,rfl⟩ := toLex.surjective x <;> obtain ⟨j|y,rfl⟩ := toLex.surjective y
    · have t : first r i.val = first r j.val := congrArg Prod.fst e
      have u := congrArg Finset.card t
      rw [card_first i.isLt.le,card_first j.isLt.le] at u
      rw [show i = j from Fin.ext u]
    · exact (ne i (congrArg Prod.fst e)).elim
    · exact (ne j (congrArg Prod.fst e.symm)).elim
    · have t : f x = f y := congrArg Prod.snd e
      rw [fi t]
  · intro x y l
    obtain ⟨i|x,rfl⟩ := toLex.surjective x <;> obtain ⟨j|y,rfl⟩ := toLex.surjective y
    · have t := Sum.Lex.inl_le_inl_iff.mp l
      exact ⟨fun b hb => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hb).2).trans_le t⟩,le_rfl⟩
    · exact ⟨subset_univ _,fm (hw _)⟩
    · exact (Sum.Lex.not_inr_le_inl l).elim
    · exact ⟨le_rfl,fm (Sum.Lex.inr_le_inr_iff.mp l)⟩

theorem weak_card {f : P → Cube n} (hf : Weak f) : StrictMono (fun x => (f x).card) :=
  fun _ _ lt => card_lt_card ⟨hf.2 lt.le,fun h =>
    lt.ne (hf.1 (Subset.antisymm (hf.2 lt.le) h))⟩

variable [Fintype P]

/-- Delete the fixed ones and fixed zeros of a common interval. -/
theorem interval_bound {A B : Cube n} {f : P → Cube n} (hf : Weak f)
    (l : ∀ x, A ⊆ f x) (u : ∀ x, f x ⊆ B) :
    dim P ≤ (B \ A).card := by
  let S := B \ A
  let e := fun a => KeyEquiv S (.inl a)
  refine dim_le ⟨fun x => takeBits e (f x),?_,fun _ _ h => take_mono _ (hf.2 h)⟩
  intro x y eq
  dsimp only at eq
  apply hf.1
  ext i
  by_cases b : i ∈ A
  · exact iff_of_true (l _ b) (l _ b)
  by_cases c : i ∈ B
  · obtain ⟨a,rfl⟩ := key_hits S i (mem_sdiff.mpr ⟨c,b⟩)
    rw [← take_mem e (f x) a,eq,take_mem]
  exact iff_of_false (fun h => c (u _ h)) (fun h => c (u _ h))

theorem head_dim (r : ℕ) {w : P} (hw : ∀ x, w ≤ x) :
    dim (Head r P) = r + dim P := by
  apply le_antisymm
  · obtain ⟨f,hf⟩ := dim_spec (P := P)
    exact dim_le (by
      obtain ⟨u,i,l⟩ := (head_into r hw (show Into P (Cube (dim P)) from ⟨f,hf⟩)).trans
        (show Into (Cube r × Cube (dim P)) (Cube (r+dim P)) from ⟨join,join_inj,join_mono⟩)
      exact ⟨u,i,l⟩)
  obtain ⟨f,hf⟩ := dim_spec (P := Head r P)
  let g : P → Cube (dim (Head r P)) := fun x => f (toLex (.inr x))
  have wg : Weak g := by
    refine ⟨fun _ _ h => Sum.inr.inj (toLex.injective (hf.1 h)),fun _ _ l =>
      hf.2 (Sum.Lex.inr l)⟩
  let v (i : Fin r) := f (toLex (.inl i))
  have lt (i : Fin r) : (v i).card < (g w).card := weak_card hf (Sum.Lex.sep _ _)
  let t : Fin r → Fin (g w).card := fun i => ⟨_,lt i⟩
  have ht : StrictMono t := fun _ _ l => weak_card hf (Sum.Lex.inl l)
  have cl : r ≤ (g w).card := by simpa using Fintype.card_le_of_injective _ ht.injective
  have cu := interval_bound wg (fun x => wg.2 (hw x)) (fun x => subset_univ _)
  have eq := card_sdiff_add_card_eq_card (subset_univ (g w))
  rw [card_fin] at eq
  omega

theorem K_bottom {a : Fin (m+1) → ℕ} (p : ∀ i, 0 < a i) (b : ∀ i, a i ≤ bin m i) :
    ∃ w : K a, ∀ x, w ≤ x := by
  refine ⟨⟨0,⟨0,p 0⟩⟩,?_⟩
  rintro ⟨i,k⟩
  by_cases e : i = 0
  · subst i
    have l := b 0
    simp [bin] at l
    have eq : k = ⟨0,p 0⟩ := Fin.ext (by simp only; omega)
    rw [eq]
  exact Or.inr (show (0 : Fin (m+1)) < i from lt_of_le_of_ne (Fin.zero_le _) (Ne.symm e))

#print axioms head_dim
end
end OrdRanks
