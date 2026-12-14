import BlocksLP
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! A capacitated zero-one matrix, obtained by splitting every possible edge
into a private auxiliary pair of vertices in Hall's theorem. -/
open Finset
open scoped Classical
noncomputable section
namespace Slots
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [Fintype J]

abbrev Copies {I : Type} (a : I → ℕ) := Σ i, Fin (a i)

def ports {I : Type} (a : I → ℕ) (s : Finset I) : Finset (Copies a) :=
  s.sigma fun _ => univ
@[simp] theorem port_card {I : Type} (a : I → ℕ) (s : Finset I) :
    (ports a s).card = ∑ i ∈ s, a i := by simp [ports]

def perm (a : I → ℕ) (b : J → ℕ) :
    (Copies a ⊕ I × J) → (I × J ⊕ Copies b) → Prop
  | .inl i,.inl e => e.1=i.1
  | .inl _,.inr _ => False
  | .inr e,.inl f => e=f
  | .inr e,.inr j => e.2=j.1

def Cut (a : I → ℕ) (b : J → ℕ) : Prop :=
  ∀ (S : Finset I) (T : Finset J),
    ∑ i ∈ S, a i ≤ S.card * (univ \ T).card + ∑ j ∈ T, b j

theorem hall (a : I → ℕ) (b : J → ℕ) (cut : Cut a b) :
    ∃ F : (Copies a ⊕ I × J) → (I × J ⊕ Copies b),
      Function.Injective F ∧ ∀ x, perm a b x (F x) := by
  let t x := univ.filter (perm a b x)
  have h (u : Finset (Copies a ⊕ I × J)) : u.card ≤ (u.biUnion t).card := by
    let S := u.toLeft.image Sigma.fst
    let T := u.toRight.image Prod.snd
    let Z := u.biUnion t
    have x : u.toLeft ⊆ ports a S := by
      intro e he
      exact mem_sigma.mpr ⟨mem_image_of_mem _ he,mem_univ _⟩
    have y : ports b T ⊆ Z.toRight := by
      intro j hj
      obtain ⟨e,he,ee⟩ := mem_image.mp (mem_sigma.mp hj).1
      exact mem_toRight.mpr (mem_biUnion.mpr
        ⟨.inr e,mem_toRight.mp he,mem_filter.mpr ⟨mem_univ _,ee⟩⟩)
    have z : (S ×ˢ (univ \ T)) ∪ u.toRight ⊆ Z.toLeft := by
      intro e h
      rcases mem_union.mp h with l|r
      · obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_product.mp l).1
        exact mem_toLeft.mpr (mem_biUnion.mpr
          ⟨.inl i,mem_toLeft.mp hi,mem_filter.mpr ⟨mem_univ _,eq.symm⟩⟩)
      exact mem_toLeft.mpr (mem_biUnion.mpr
        ⟨.inr e,mem_toRight.mp r,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
    have dis : Disjoint (S ×ˢ (univ \ T)) u.toRight := disjoint_left.mpr
      fun _ l r => (mem_sdiff.mp (mem_product.mp l).2).2 (mem_image_of_mem _ r)
    have lo := card_le_card x
    have hi := card_le_card y
    have hi' := card_le_card z
    rw [port_card] at lo hi
    rw [card_union_of_disjoint dis,card_product] at hi'
    change u.card ≤ Z.card
    rw [← card_toLeft_add_card_toRight (u:=u),← card_toLeft_add_card_toRight (u:=Z)]
    have := cut S T
    omega
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp h
  exact ⟨f,inj,fun x => (mem_filter.mp (hf x)).2⟩

theorem arrange [DecidableEq J] (a : I → ℕ) (b : J → ℕ) (cut : Cut a b) :
    ∃ v : ∀ i, Fin (a i) → J, (∀ i, Function.Injective (v i)) ∧
      ∀ j, (univ.filter fun i => ∃ l, v i l = j).card ≤ b j := by
  obtain ⟨F,inj,h⟩ := hall a b cut
  have ex (i) (l : Fin (a i)) : ∃ j, F (.inl ⟨i,l⟩) = .inl (i,j) := by
    have q := h (.inl ⟨i,l⟩)
    cases e : F (.inl ⟨i,l⟩) with
    | inl p =>
      rw [e] at q
      exact ⟨p.2,congrArg Sum.inl (Prod.ext q rfl)⟩
    | inr y => rw [e] at q;exact False.elim q
  choose v hv using ex
  refine ⟨v,?_,?_⟩
  · intro i l k eq
    have e := hv i l
    rw [eq,← hv i k] at e
    simpa using inj e
  intro j
  let T := univ.filter fun i => ∃ l, v i l = j
  have inc : T.image (fun i => F (.inr (i,j))) ⊆ (ports b {j}).image Sum.inr := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨l,eq⟩ := (mem_filter.mp hi).2
    have a := h (.inr (i,j))
    cases e : F (.inr (i,j)) with
    | inl p =>
      rw [e] at a
      have f := hv i l
      rw [eq,show (i,j) = p from a,← e] at f
      cases inj f
    | inr u =>
      rw [e] at a
      exact mem_image.mpr ⟨u,mem_sigma.mpr
        ⟨mem_singleton.mpr (Eq.symm (show j=u.fst from a)),mem_univ _⟩,rfl⟩
  have g := (card_le_card inc).trans card_image_le
  have ii : Function.Injective (fun i => F (.inr (i,j))) :=
    fun _ _ e => (Prod.mk.inj (Sum.inr.inj (inj e))).1
  rw [card_image_of_injective _ ii,port_card,sum_singleton] at g
  exact g

end Slots

namespace Slots
open Finset
open scoped Classical
variable {G J : Type} [Fintype G] [Fintype J]

theorem grouped_cut (c len : G → ℕ) (b : J → ℕ)
    (groups : ∀ S : Finset G, S.Nonempty →
      ∑ g ∈ S, c g * len g ≤ ∑ j, min (b j) (∑ g ∈ S, c g)) :
    Cut (fun i : Copies c => len i.1) b := by
  intro U T
  let k := (univ \ T).card
  let S := univ.filter fun g => k < len g
  have all : ∑ g ∈ S, c g * len g ≤ ∑ j, min (b j) (∑ g ∈ S, c g) := by
    by_cases e : S.Nonempty
    · exact groups S e
    · rw [not_nonempty_iff_eq_empty.mp e];simp
  have upper : ∑ j, min (b j) (∑ g ∈ S, c g) ≤
      ∑ j ∈ T, b j + k * ∑ g ∈ S, c g := by
    rw [← sum_add_sum_compl T,compl_eq_univ_sdiff]
    apply Nat.add_le_add (sum_le_sum fun j _ => min_le_left _ _)
    simpa only [smul_eq_mul] using sum_le_card_nsmul (univ \ T)
      (fun j => min (b j) (∑ g ∈ S, c g)) (∑ g ∈ S, c g) (fun j _ => min_le_right _ _)
  let f (i : Copies c) := len i.fst-k
  have sub : ∑ i ∈ U, f i ≤ ∑ i ∈ ports c S, f i := by
    rw [← sum_filter_of_ne (p:=fun i => i.fst ∈ S)
      (show ∀ i ∈ U, f i ≠ 0 → i.fst ∈ S from
        fun i _ ne => mem_filter.mpr ⟨mem_univ _,Nat.lt_of_not_ge (fun le => ne (Nat.sub_eq_zero_of_le le))⟩)]
    exact sum_le_sum_of_subset_of_nonneg (fun x h =>
      mem_sigma.mpr ⟨(mem_filter.mp h).2,mem_univ _⟩) (by intros;omega)
  have paid : ∑ i ∈ ports c S, f i + k * ∑ g ∈ S, c g = ∑ g ∈ S, c g * len g := by
    unfold ports f
    rw [sum_sigma,mul_sum,← sum_add_distrib]
    refine sum_congr rfl (fun g hg => ?_)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [mul_comm k,← mul_add,Nat.sub_add_cancel (mem_filter.mp hg).2.le]
  have step : ∑ i ∈ U, len i.1 ≤ ∑ i ∈ U, (k+f i) := by
    apply sum_le_sum
    intro i _
    unfold f
    omega
  rw [sum_add_distrib,sum_const,smul_eq_mul] at step
  have endp := all.trans upper
  change ∑ i ∈ U, len i.1 ≤ U.card*k + _
  omega

end Slots
