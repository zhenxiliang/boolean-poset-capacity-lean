import OrdGreedy
import OrdFull

/-!
# The s largest ranks and the height obstruction in R3
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {t s i j : ℕ}

def center (t s : ℕ) := (t+1-s)/2
def middleRanks (t s : ℕ) := univ.filter (fun j : Fin (t+1) =>
    center t s ≤ j.val ∧ j.val < center t s+s)
def largest (t s : ℕ) := ∑ j ∈ middleRanks t s, bin t j

theorem middle_card (u : s ≤ t+1) : (middleRanks t s).card = s := by
  conv_rhs => rw [← card_range s]
  symm
  apply card_bij (fun j hj => (⟨center t s+j,by
    have := mem_range.mp hj
    unfold center
    omega⟩ : Fin (t+1)))
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,by dsimp; have := mem_range.mp hj; omega⟩
  · intro i hi j hj e
    exact Nat.add_left_cancel (congrArg (@Fin.val (t+1)) e)
  intro x hx
  obtain ⟨l,r⟩ := (mem_filter.mp hx).2
  exact ⟨x.val-center t s,mem_range.mpr (by omega),Fin.ext (Nat.add_sub_of_le l)⟩

theorem middle_high {j : Fin (t+1)} (e : j ∈ middleRanks t s) :
    t.choose (center t s) ≤ bin t j := by
  obtain ⟨l,r⟩ := (mem_filter.mp e).2
  unfold bin
  by_cases b : j.val ≤ t/2
  · exact rising l b
  rw [← Nat.choose_symm (show j.val ≤ t by omega)]
  unfold center at *
  exact rising (by omega) (by omega)

theorem middle_low (p : 0 < s) {j : Fin (t+1)} (e : j ∉ middleRanks t s) :
    bin t j ≤ t.choose (center t s) := by
  have b : ¬(center t s ≤ j.val ∧ j.val < center t s+s) :=
    fun h => e (mem_filter.mpr ⟨mem_univ _,h⟩)
  unfold bin center at *
  by_cases l : j.val < (t+1-s)/2
  · exact rising l.le (by omega)
  rw [← Nat.choose_symm (show j.val ≤ t by omega)]
  exact rising (by omega) (by omega)

theorem sum_middle {f : Fin (t+1) → ℕ} {b : ℕ} {S : Finset (Fin (t+1))}
    (low : ∀ j ∉ middleRanks t s, f j ≤ b) (high : ∀ j ∈ middleRanks t s, b ≤ f j)
    (c : S.card ≤ (middleRanks t s).card) :
    ∑ j ∈ S, f j ≤ ∑ j ∈ middleRanks t s, f j := by
  let M := middleRanks t s
  have e : (S \ M).card ≤ (M \ S).card := by
    have l := card_sdiff_add_card_inter S M
    have r := card_sdiff_add_card_inter M S
    rw [inter_comm M S] at r
    change S.card ≤ M.card at c
    omega
  have x : ∑ j ∈ S \ M, f j ≤ ∑ j ∈ M \ S, f j := by
    calc
      _ ≤ ∑ _ ∈ S \ M, b := sum_le_sum (fun j hj => low _ (mem_sdiff.mp hj).2)
      _ ≤ ∑ _ ∈ M \ S, b := by simp only [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ e
      _ ≤ _ := sum_le_sum (fun j hj => high _ (mem_sdiff.mp hj).1)
  have a := sum_sdiff (f := f) (inter_subset_left (s₁ := S) (s₂ := M))
  have d := sum_sdiff (f := f) (inter_subset_right (s₁ := S) (s₂ := M))
  have aa : S \ (S ∩ M) = S \ M := by ext j; simp
  have dd : M \ (S ∩ M) = M \ S := by ext j; simp
  rw [aa] at a
  rw [dd] at d
  change _ ≤ ∑ j ∈ M, f j
  omega

theorem largest_spec (p : 0 < s) (u : s ≤ t+1) :
    IsGreatest {n | ∃ S : Finset (Fin (t+1)), S.card = s ∧ ∑ j ∈ S, bin t j = n}
      (largest t s) := by
  refine ⟨⟨_,middle_card u,rfl⟩,?_⟩
  rintro _ ⟨S,c,rfl⟩
  exact sum_middle (fun _ e => middle_low p e) (fun _ e => middle_high e)
    (by rw [c,middle_card u])

theorem rank_height_necessary {P : Type} [PartialOrder P] [Fintype P]
    (p : 0 < s) (u : s ≤ t+1) (c : Height P (s+1)) (bad : ¬Feasible P t) :
    2^t - largest t s + s < Fintype.card P := by
  obtain ⟨r,hr⟩ := height_rank c.2
  obtain ⟨S,l,b⟩ := deficit (bin_pos t) hr bad
  let f := fun i => bin t i - 1
  have m : ∑ i ∈ S, f i ≤ ∑ i ∈ middleRanks t s, f i :=
    sum_middle (b := t.choose (center t s) - 1)
      (fun _ e => Nat.sub_le_sub_right (middle_low p e) 1)
      (fun _ e => Nat.sub_le_sub_right (middle_high e) 1) (by rw [middle_card u]; omega)
  have w : (∑ i ∈ middleRanks t s, f i) + s = largest t s := by
    have e : s = ∑ _ ∈ middleRanks t s, 1 := by simp [middle_card u]
    conv_lhs => rhs; rw [e]
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (bin_pos _ _))
  have v : largest t s ≤ 2^t := by
    rw [← bin_sum]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [bin_sum] at b
  change 2^t < Fintype.card P + ∑ i ∈ S, f i at b
  omega

#print axioms largest_spec
#print axioms rank_height_necessary
end
end OrdRanks
