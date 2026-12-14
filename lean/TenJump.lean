import BlocksPack
import Mathlib.Data.Nat.Choose.Sum

/-! The kernel for extending a fixed subset to a uniformly distributed superset
of specified rank. All estimates are finite. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Route
set_option maxHeartbeats 1100000
variable {m k n a b : ℕ}

theorem choose_left (le : a ≤ b) (e : b ≤ n / 2) : n.choose a ≤ n.choose b := by
  induction b, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem choose_middle (le : a ≤ k) (e : k+a ≤ n) : n.choose a ≤ n.choose k := by
  by_cases p : k ≤ n / 2
  · exact choose_left le p
  have h : k ≤ n := by omega
  rw [← Nat.choose_symm h]
  exact choose_left (by omega) (by omega)

theorem choose_min (ak : a ≤ k) (kb : k ≤ b) (bn : b ≤ n) :
    min (n.choose a) (n.choose b) ≤ n.choose k := by
  by_cases h : k ≤ n / 2
  · exact (min_le_left _ _).trans (choose_left ak h)
  have kn : k ≤ n := by omega
  refine (min_le_right _ _).trans ?_
  rw [← Nat.choose_symm bn,← Nat.choose_symm kn]
  exact choose_left (by omega) (by omega)

theorem huge_choose (hm : 2^30 ≤ m) (gap : 30 ≤ k) (tail : k+m/4 ≤ n) :
    m^24 ≤ n.choose k := by
  have l : (m/4).choose 30 ≤ n.choose k :=
    (Nat.choose_le_choose 30 (by omega : m/4 ≤ n)).trans
      (choose_middle gap (by omega))
  apply le_trans _ l
  apply le_of_mul_le_mul_left _ (Nat.factorial_pos 30)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  apply le_trans _ (Nat.pow_sub_le_descFactorial _ _)
  apply le_of_mul_le_mul_left _ (show 0 < 5^30 by positivity)
  have v : 5^30 * Nat.factorial 30 ≤ m^6 :=
    le_trans (by decide +kernel : 5^30 * Nat.factorial 30 ≤ (2^30)^6) (Nat.pow_le_pow_left hm 6)
  rw [← Nat.mul_assoc,← mul_pow]
  apply (Nat.mul_le_mul_right _ v).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_left (by omega) 30

def den (m s k : ℕ) : ℝ := (Nat.choose (m-s) (k-s) : ℝ)
def step (X : Cube m) (k : ℕ) (Y : Cube m) : ℝ :=
  if X ⊆ Y ∧ Y.card = k then 1 / den m X.card k else 0

theorem nonneg (X : Cube m) (k) (Y) : 0 ≤ step X k Y := by
  unfold step den
  split <;> positivity

theorem bounds {X Y : Cube m} (hm : 2^30 ≤ m) (gap : X.card + 30 ≤ k)
    (tail : k+m/4 ≤ m) (h : step X k Y ≠ 0) :
    1/(2:ℝ)^m ≤ step X k Y ∧ step X k Y ≤ 1/(m:ℝ)^24 := by
  unfold step at *
  split
  · have hi : (m:ℝ)^24 ≤ den m X.card k := by
      unfold den
      exact_mod_cast huge_choose (k:=k-X.card) (n:=m-X.card) hm (by omega) (by omega)
    have up : den m X.card k ≤ (2:ℝ)^m := by
      unfold den
      exact_mod_cast (Nat.choose_le_choose (k-X.card) (Nat.sub_le m X.card)).trans
        (Nat.choose_le_two_pow _ _ (by omega)).le
    have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact ⟨one_div_le_one_div_of_le (lt_of_lt_of_le (by positivity) hi) up,
      one_div_le_one_div_of_le (by positivity) hi⟩
  · split at h <;> contradiction

theorem interval_count (X Z : Cube m) (xz : X ⊆ Z) (le : X.card ≤ k) :
    (univ.filter fun Y : Cube m => (X ⊆ Y ∧ Y.card = k) ∧ Y ⊆ Z).card =
    (Z.card - X.card).choose (k-X.card) := by
  have c : (Z \ X).card = Z.card - X.card := by
    have := card_sdiff_add_card_eq_card xz
    omega
  rw [← c,← card_powersetCard]
  apply card_bij (fun Y _ => Y \ X)
  · intro Y h
    obtain ⟨_,⟨xy,cy⟩,yz⟩ := mem_filter.mp h
    refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff yz Subset.rfl,?_⟩
    have := card_sdiff_add_card_eq_card xy
    omega
  · intro Y h W hw e
    rw [← union_sdiff_of_subset (mem_filter.mp h).2.1.1,
      ← union_sdiff_of_subset (mem_filter.mp hw).2.1.1,e]
  · intro W h
    obtain ⟨sub,cw⟩ := mem_powersetCard.mp h
    have dis : Disjoint X W :=
      Finset.disjoint_left.mpr fun _ hx hw => (mem_sdiff.mp (sub hw)).2 hx
    have e : (X ∪ W).card = k := by rw [card_union_of_disjoint dis,cw];omega
    refine ⟨X ∪ W,mem_filter.mpr ⟨mem_univ _,⟨subset_union_left,e⟩,
      union_subset xz (sub.trans sdiff_subset)⟩,?_⟩
    ext i
    have n : i ∈ W → i ∉ X := fun hw => (mem_sdiff.mp (sub hw)).2
    simp only [mem_sdiff,mem_union]
    tauto

theorem step_total (X : Cube m) (le : X.card ≤ k) (kn : k ≤ m) :
    ∑ Y, step X k Y = 1 := by
  have c := interval_count X univ (subset_univ _) le
  simp only [subset_univ,and_true,card_univ,Fintype.card_fin] at c
  simp only [step,← sum_filter,sum_const,nsmul_eq_mul,c,den]
  have p : (0:ℝ) < (Nat.choose (m-X.card) (k-X.card):ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  field_simp

theorem bridge (X Z : Cube m) (le : X.card ≤ k) (kz : k ≤ Z.card) :
    ∑ Y, step X k Y * step Y Z.card Z = step X Z.card Z := by
  by_cases sub : X ⊆ Z
  · have reduce (Y : Cube m) :
        step X k Y * step Y Z.card Z =
        if (X ⊆ Y ∧ Y.card = k) ∧ Y ⊆ Z then
          (1 / den m X.card k) * (1 / den m k Z.card) else 0 := by
      unfold step
      by_cases u : X ⊆ Y ∧ Y.card = k
      · rw [if_pos u,u.2]
        simp [mul_ite,u.1]
      · rw [if_neg u,zero_mul,if_neg (fun h => u h.1)]
    simp only [reduce,← sum_filter,sum_const,nsmul_eq_mul,interval_count X Z sub le]
    simp only [step,sub,and_self,if_true,den]
    have z : Z.card ≤ m := by simpa using card_le_univ Z
    have p := Nat.choose_mul (by omega : Z.card-X.card ≤ m-X.card)
      (by omega : k-X.card ≤ Z.card-X.card)
    rw [show m-X.card-(k-X.card)=m-k by omega,show Z.card-X.card-(k-X.card)=Z.card-k by omega] at p
    have a := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.choose_pos (by omega : k-X.card ≤ m-X.card))
    have b := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.choose_pos (by omega : Z.card-k ≤ m-k))
    have c := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.choose_pos (by omega : Z.card-X.card ≤ m-X.card))
    field_simp
    rw [mul_comm]
    exact_mod_cast p
  · rw [step,if_neg (fun h => sub h.1)]
    apply sum_eq_zero
    intro Y _
    by_cases xy : X ⊆ Y
    · have e : ¬ Y ⊆ Z := fun h => sub (xy.trans h)
      simp [step,e]
    · simp [step,xy]

end Route
