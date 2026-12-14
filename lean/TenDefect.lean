import TenError
import TenStitchAPI

/-! Converting a fractional weight matrix with both row and column errors
to a Hall deficit. -/
open TestRounding Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Moment
set_option maxHeartbeats 1500000
variable {V I : Type} {N : ℕ}

def discrepancy (L R : Finset V) (i : Option I) (z : V → Option I)
    (W : V → V → ℝ) :=
  ∑ x ∈ L, |(∑ y ∈ R, W x y)-label i z x|

def layer (N k : ℕ) : Finset (Cube N) := univ.filter (fun X => X.card=k)

@[simp] theorem mem_layer {X : Cube N} {k : ℕ} : X ∈ layer N k ↔ X.card=k := by simp [layer]

@[simp] theorem layer_size (k : ℕ) : (layer N k).card = N.choose k := by
  have eq : layer N k = univ.powersetCard k := by ext; simp [mem_powersetCard]
  rw [eq,card_powersetCard,card_univ,Fintype.card_fin]

theorem disc_nn (L R : Finset V) (i : Option I) (z : V → Option I)
    (W : V → V → ℝ) : 0 ≤ discrepancy L R i z W := sum_nonneg fun _ _ => abs_nonneg _

open Slots in
theorem as_defect (z : Cube N → Option I) (i : I) (l r : ℕ)
    (W : Cube N → Cube N → ℝ) (nn : ∀ x y, 0 ≤ W x y)
    (cover : ∀ x y, W x y ≠ 0 → x ⊆ y ∧ z y = some i) :
    Defect (painted z i l) (painted z i r)
      (discrepancy (layer N l) (layer N r) (some i) z W +
      discrepancy (layer N r) (layer N l) (some i) z (fun y x => W x y)) := by
  intro U hU
  let L := layer N l
  let R := layer N r
  let T := reach U (painted z i r)
  have u : U ⊆ L := fun _ h => mem_layer.mpr (mem_filter.mp (hU h)).2.1
  have t : T ⊆ R := fun _ h => mem_layer.mpr (mem_filter.mp (mem_filter.mp h).1).2.1
  have lo := sum_le_sum (s:=U) (f:=fun _ => (1:ℝ)) (g:=fun x =>
      (∑ y ∈ R,W x y)+|(∑ y ∈ R,W x y)-label (some i) z x|) (by
        intro x hx
        dsimp only
        rw [label,if_pos (mem_filter.mp (hU hx)).2.2]
        linarith [neg_le_abs ((∑ y ∈ R,W x y)-1)])
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib] at lo
  have a : ∑ x ∈ U, |(∑ y ∈ R,W x y)-label (some i) z x| ≤
      discrepancy L R (some i) z W :=
    sum_le_sum_of_subset_of_nonneg u (fun _ _ _ => abs_nonneg _)
  have hi := sum_le_sum (s:=T) (f:=fun y => ∑ x ∈ L,W x y)
    (g:=fun y => (1:ℝ)+|(∑ x ∈ L,W x y)-label (some i) z y|) (by
      intro y hy
      dsimp only
      rw [label,if_pos (mem_filter.mp (mem_filter.mp hy).1).2.2]
      linarith [le_abs_self ((∑ x ∈ L,W x y)-1)])
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hi
  have b : ∑ y ∈ T, |(∑ x ∈ L,W x y)-label (some i) z y| ≤
      discrepancy R L (some i) z (fun y x => W x y) :=
    sum_le_sum_of_subset_of_nonneg t (fun _ _ _ => abs_nonneg _)
  have cross : (∑ x ∈ U, ∑ y ∈ R,W x y) ≤ ∑ y ∈ T, ∑ x ∈ L,W x y := by
    rw [sum_comm]
    have e : (∑ y ∈ T, ∑ x ∈ U,W x y) = ∑ y ∈ R, ∑ x ∈ U,W x y := by
      apply sum_subset t
      intro y hy ht
      apply sum_eq_zero
      intro x hx
      by_contra! nz
      obtain ⟨sub,yes⟩ := cover x y nz
      exact ht (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mem_layer.mp hy,yes⟩,x,hx,sub⟩)
    rw [← e]
    exact sum_le_sum fun y _ => sum_le_sum_of_subset_of_nonneg u (fun _ _ _ => nn _ _)
  change _ ≤ (T.card:ℝ) + (discrepancy L R _ _ _ + discrepancy R L _ _ _)
  linarith

def edge (i : Option I) (A B : V → Finset V) (w : ℝ) (corr : Bool)
    (z : V → Option I) (x y : V) : ℝ :=
  if y ∈ A x then label i z x *
    (if corr then max 0 (raw i (A x) B w y z) else w * label i z y) else 0

theorem edge_pos (i : Option I) (A B : V → Finset V) {w : ℝ} (wp : 0 < w)
    (corr : Bool) (z : V → Option I) (x y : V) :
    0 ≤ edge i A B w corr z x y := by
  unfold edge
  split
  · apply mul_nonneg
    · unfold label;split <;> norm_num
    split
    · exact le_max_left _ _
    · unfold label;split <;> positivity
  exact le_rfl

theorem edge_active {i : Option I} {A B : V → Finset V} {w : ℝ}
    {corr : Bool} {z : V → Option I} {x y : V} (nz : edge i A B w corr z x y ≠ 0) :
    y ∈ A x ∧ z y = i := by
  by_cases h : y ∈ A x
  · refine ⟨h,?_⟩
    by_contra e
    simp [edge,h,raw,label,e] at nz
  simp [edge,h] at nz

theorem flip_edge {A B : V → Finset V} {x y : V} (adj : y ∈ A x ↔ x ∈ B y)
    (i : Option I) (w : ℝ) (corr : Bool) (z : V → Option I) :
    edge i A B w corr z x y = edge i B A w corr z y x := by
  unfold edge
  simp only [adj]
  have e : 1-diff i (A x) w z-diff i (B y) w z =
      1-diff i (B y) w z-diff i (A x) w z := by ring
  unfold raw
  rw [e]
  unfold label
  split_ifs <;> simp

theorem edge_sum {A B : V → Finset V} {R : Finset V} {x : V} (inside : A x ⊆ R)
    (i : Option I) (w : ℝ) (corr : Bool) (z : V → Option I) :
    (∑ y ∈ R, edge i A B w corr z x y) =
      label i z x * (if corr then ∑ y ∈ A x, max 0 (raw i (A x) B w y z)
        else w * ∑ y ∈ A x, label i z y) := by
  simp only [edge,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr inside,← mul_sum]
  split <;> simp [*,← mul_sum]

end Moment
