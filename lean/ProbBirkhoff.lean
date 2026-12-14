import ProbBase
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Perm

/-! Fractional left matchings as laws of injections. We use a square matrix on
the disjoint union of the two vertex sets. No cardinality cases are needed. -/
namespace TestRounding
open Finset
open scoped Classical
noncomputable section
variable {I Y : Type} [Fintype I] [Fintype Y]

/-- The positive entries support an injection, by the finite Hall theorem. -/
theorem positiveInjection (M : I → Y → ℝ) {s : ℝ} (hs : 0 < s)
    (hn : ∀ i y, 0 ≤ M i y) (hr : ∀ i, ∑ y, M i y = s)
    (hc : ∀ y, ∑ i, M i y ≤ s) :
    ∃ f : I → Y, Function.Injective f ∧ ∀ i, 0 < M i (f i) := by
  let t := fun i => univ.filter fun y => 0 < M i y
  have hall (u : Finset I) : u.card ≤ (u.biUnion t).card := by
    have h : (u.card:ℝ) * s ≤ (u.biUnion t).card * s := calc
      _ = ∑ i ∈ u, ∑ y, M i y := by simp [hr]
      _ = ∑ i ∈ u, ∑ y ∈ u.biUnion t, M i y := by
        apply sum_congr rfl
        intro i hi
        symm
        refine sum_subset (subset_univ _) ?_
        intro y _ hy
        exact le_antisymm (not_lt.mp (fun k => hy (mem_biUnion.mpr
          ⟨i,hi,mem_filter.mpr ⟨mem_univ _,k⟩⟩))) (hn i y)
      _ = ∑ y ∈ u.biUnion t, ∑ i ∈ u, M i y := sum_comm
      _ ≤ ∑ _y ∈ u.biUnion t, s := sum_le_sum fun y _ =>
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hn i y).trans (hc y)
      _ = _ := by simp
    exact_mod_cast (le_of_mul_le_mul_right h hs)
  obtain ⟨f,hf,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f,hf,fun i => (mem_filter.mp (h i)).2⟩

private def nz (M : I → I → ℝ) :=
  univ.filter fun e : I × I => M e.1 e.2 ≠ 0

private theorem decompose [DecidableEq I] [Nonempty I] (M : I → I → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hn : ∀ i j, 0 ≤ M i j) (hr : ∀ i, ∑ j, M i j = s)
    (hc : ∀ j, ∑ i, M i j = s) :
    ∃ w : Equiv.Perm I → ℝ, (∀ σ, 0 ≤ w σ) ∧ (∑ σ, w σ) = s ∧
      ∀ i j, (∑ σ, w σ * (if σ i = j then 1 else 0)) = M i j := by
  generalize hcard : (nz M).card = n
  induction n using Nat.strong_induction_on generalizing M s with
  | h n ih =>
    rcases hs.eq_or_lt with eq|hs
    · subst s
      refine ⟨fun _ => 0, by simp, by simp, fun i j => ?_⟩
      have z := (sum_eq_zero_iff_of_nonneg (fun y _ => hn i y)).mp (hr i) j (mem_univ _)
      simp [z]
    obtain ⟨f,hf,hpos⟩ := positiveInjection M hs hn hr (fun j => (hc j).le)
    let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩)
    obtain ⟨i,_,hmin⟩ := exists_min_image univ (fun i => M i (σ i)) univ_nonempty
    let a := M i (σ i)
    have ha : 0 < a := hpos i
    have le : a ≤ s := by
      rw [←hr i]
      exact single_le_sum (fun j _ => hn i j) (mem_univ (σ i))
    let N := fun x y => M x y - (if σ x = y then a else 0)
    have nn (x y : I) : 0 ≤ N x y := by
      unfold N
      split
      · rename_i eq
        subst y
        exact sub_nonneg.mpr (hmin x (mem_univ _))
      · simpa using hn x y
    have row (x : I) : ∑ y, N x y = s-a := by
      simp [N,sum_sub_distrib,hr]
    have col (y : I) : ∑ x, N x y = s-a := by
      simp [N,sum_sub_distrib,hc,← σ.eq_symm_apply]
    have sub : nz N ⊆ nz M := by
      apply monotone_filter_right
      rintro ⟨x,y⟩ h k
      apply h
      change M x y = 0 at k
      have z := nn x y
      exact le_antisymm (by unfold N; rw [k]; split <;> linarith) z
    have lt : (nz N).card < n := by
      rw [←hcard]
      apply card_lt_card
      apply (ssubset_iff_of_subset sub).mpr
      exact ⟨(i,σ i),mem_filter.mpr ⟨mem_univ _,ha.ne'⟩,by simp [nz,N,a]⟩
    obtain ⟨w,hw,sw,mw⟩ := ih _ lt N (sub_nonneg.mpr le) nn row col rfl
    refine ⟨fun τ => w τ + if σ = τ then a else 0,?_,?_,?_⟩
    · intro τ
      exact add_nonneg (hw τ) (by split <;> linarith)
    · simp [sum_add_distrib,sw]
    · intro x y
      simp only [add_mul,sum_add_distrib,mw,ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte,N]
      split <;> ring

theorem permutationLaw [DecidableEq I] (M : I → I → ℝ)
    (hn : ∀ i j, 0 ≤ M i j) (hr : ∀ i, ∑ j, M i j = 1)
    (hc : ∀ j, ∑ i, M i j = 1) :
    ∃ P : Law (Equiv.Perm I), ∀ i j, P.prob (fun σ => σ i = j) = M i j := by
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨⟨fun _ => 1, by simp, by simp⟩,fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨w,hw,sw,mw⟩ := decompose M zero_le_one hn hr hc
    refine ⟨⟨w,hw,sw⟩,fun i j => ?_⟩
    rw [←mw]
    apply sum_congr rfl
    intro σ _
    by_cases h : σ i = j <;> simp [h]

private theorem positive_event {X : Type} [Fintype X] (P : Law X) (A : X → Prop)
    (x : X) (hx : 0 < P.w x) (h : A x) : 0 < P.prob A := by
  unfold Law.prob Law.avg
  apply lt_of_lt_of_le _ (single_le_sum (a := x) _ (mem_univ _))
  · simpa [h] using hx
  · intro y _
    exact mul_nonneg (P.nn _) (by dsimp only; split <;> simp)

/-- A rectangular matching distribution with exact one-edge marginals. -/
theorem matchingLaw (M : I → Y → ℝ)
    (hn : ∀ i y, 0 ≤ M i y) (hr : ∀ i, ∑ y, M i y = 1)
    (hc : ∀ y, ∑ i, M i y ≤ 1) :
    ∃ P : Law (Equiv.Perm (I ⊕ Y)),
      (∀ i y, P.prob (fun σ => σ (.inl i) = .inr y) = M i y) ∧
      ∀ σ, 0 < P.w σ → ∀ i, ∃ y, σ (.inl i) = .inr y ∧ 0 < M i y := by
  let N : (I ⊕ Y) → (I ⊕ Y) → ℝ :=
    Sum.elim (fun i => Sum.elim (fun _ => 0) (M i))
      (fun y => Sum.elim (fun i => M i y) (fun z => if y = z then 1 - ∑ i, M i y else 0))
  have nn : ∀ i j, 0 ≤ N i j := by
    rintro (i|y) (k|z)
    · exact le_rfl
    · exact hn i z
    · exact hn k y
    · dsimp only [N,Sum.elim_inr]
      split
      · exact sub_nonneg.mpr (hc _)
      · exact le_rfl
  have row : ∀ i, ∑ j, N i j = 1 := by
    rintro (i|y) <;> simp [Fintype.sum_sum_type,N,hr]
  have col : ∀ j, ∑ i, N i j = 1 := by
    rintro (i|y) <;> simp [Fintype.sum_sum_type,N,hr]
  obtain ⟨P,hP⟩ := permutationLaw N nn row col
  refine ⟨P,fun i y => hP _ _,fun σ hσ i => ?_⟩
  have h : 0 < N (.inl i) (σ (.inl i)) := by
    rw [← hP]
    exact positive_event P _ σ hσ rfl
  cases e : σ (.inl i) with
  | inl k => rw [e] at h; exact False.elim (lt_irrefl (0:ℝ) h)
  | inr y => rw [e] at h; exact ⟨y,rfl,h⟩

end
end TestRounding
