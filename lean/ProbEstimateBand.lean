import TenBudget
import LongMiddle
import SharpMiddle

/-! Exact middle-band identity for the budget and the uniform relative loss. -/
namespace Route
open Finset Real LongChains
noncomputable section
variable {m h : ℕ}

def coreWidth (m : ℕ) := m+1-2*edge m

private theorem core_start (hs : 2*edge m ≤ m) :
    start m (coreWidth m) = edge m := by unfold start coreWidth; omega

/-- In the left part of the sum we retain rank j, and in the right part rank
j + span h. The omitted interval is exactly the standard central band. -/
theorem volume_eq (hs : span h + 2*edge m ≤ m) :
    volume m h = ∑ j ∈ ranks m (coreWidth m) \ ranks m (span h), m.choose j := by
  let u := start m (span h)
  have k : edge m ≤ u ∧ u ≤ m-edge m-span h + 1 := by unfold u start; omega
  have mem (j : ℕ) : j ∈ ranks m (coreWidth m) \ ranks m (span h) ↔
      edge m ≤ j ∧ j ≤ m-edge m ∧ (j < u ∨ u+span h ≤ j) := by
    simp only [mem_sdiff,ranks,mem_Ico,core_start (show 2*edge m ≤ m by omega)]
    change (edge m ≤ j ∧ j < edge m + coreWidth m) ∧ ¬ (u ≤ j ∧ j < u+span h) ↔ _
    unfold coreWidth
    omega
  unfold volume
  apply sum_bij (fun j _ => if j < u then j else j + span h)
  · intro j hj
    rw [mem]
    obtain ⟨_,_⟩ := mem_Icc.mp hj
    split <;> omega
  · intro i _ j _ e
    split at e <;> split at e <;> omega
  · intro j hj
    rw [mem] at hj
    by_cases hj' : j < u
    · exact ⟨j,mem_Icc.mpr (by omega),if_pos hj'⟩
    · refine ⟨j-span h,mem_Icc.mpr (by omega),?_⟩
      split <;> omega
  · intro j hj
    obtain ⟨_,_⟩ := mem_Icc.mp hj
    unfold weight
    split
    · exact min_eq_left (choose_middle (by omega) (by unfold u start at *; omega))
    · have js : j + span h ≤ m := by omega
      apply min_eq_right
      rw [←Nat.choose_symm js]
      exact choose_middle (by unfold u start at *; omega) (by omega)

theorem volume_split (hs : span h + 2*edge m ≤ m) :
    volume m h + middle m (span h) + tails m (coreWidth m) = 2^m := by
  have fit : coreWidth m ≤ m+1 := Nat.sub_le _ _
  have sub := ranks_mono (d := span h) (by unfold coreWidth; omega) fit
  rw [volume_eq hs]
  have e := sum_sdiff (f := m.choose) sub
  change _ + middle m (span h) = middle m (coreWidth m) at e
  rw [e,tails,Nat.add_sub_of_le (middle_le fit)]

private theorem core_decay (hm : 2^30 ≤ m) :
    2 * exp (-((coreWidth m:ℝ)^2 / (2*m))) ≤ 4 / (m:ℝ) := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have mb : (4096:ℝ) ≤ m := by exact_mod_cast (show 4096 ≤ m by omega)
  have c : (m:ℝ) ≤ 4 * (coreWidth m:ℝ) := by
    exact_mod_cast (show m ≤ 4 * coreWidth m by unfold coreWidth edge; omega)
  let z := (coreWidth m:ℝ)^2 / (2*m)
  have hz : (m:ℝ)/32 ≤ z := by
    unfold z
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [pow_le_pow_left₀ mp.le c 2]
  have half : (m:ℝ)/64 ≤ exp (z/2) := by linarith [add_one_le_exp (z/2)]
  have big : (m:ℝ) ≤ exp z := calc
    _ ≤ (m/64:ℝ)^2 := by nlinarith
    _ ≤ exp (z/2)^2 := pow_le_pow_left₀ (by positivity) half 2
    _ = exp z := by rw [sq,←exp_add,add_halves]
  change 2 * exp (-z) ≤ _
  rw [exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) mp]
  linarith

theorem core_tail (hm : 2^30 ≤ m) :
    (tails m (coreWidth m):ℝ) ≤ 4 * (2:ℝ)^m / m := by
  have fit : coreWidth m ≤ m+1 := Nat.sub_le _ _
  apply (tail_bound (by omega : 0 < m) fit).trans
  rw [mul_comm 4, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (core_decay hm) (by positivity)

theorem volume_loss (hm : 2^30 ≤ m) (hs : span h + 2*edge m ≤ m) :
    (2:ℝ)^m - (span h:ℝ)*(m.choose (m/2):ℝ) - 4*(2:ℝ)^m/m ≤ volume m h ∧
    (volume m h:ℝ) ≤ 2^m := by
  have eq : (volume m h:ℝ) + middle m (span h) + tails m (coreWidth m) = 2^m := by
    exact_mod_cast volume_split hs
  have b : middle m (span h) ≤ span h * m.choose (m/2) := calc
    _ ≤ ∑ _j ∈ ranks m (span h), m.choose (m/2) :=
      sum_le_sum (fun j _ => Nat.choose_le_middle j m)
    _ = _ := by simp [ranks_card]
  have b' : (middle m (span h):ℝ) ≤ (span h:ℝ) * m.choose (m/2) := by exact_mod_cast b
  constructor
  · linarith only [eq,b',core_tail hm]
  · rw [←eq]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem rel_allowance (hm : 2^30 ≤ m) (hh : 1 ≤ h) (hs : span h + 2*edge m ≤ m) :
    (2:ℝ)^m - 30*((h-1:ℕ):ℝ)*(m.choose (m/2):ℝ) - 16*(2:ℝ)^m/m ≤ allowance m h := by
  obtain ⟨lo,hi⟩ := volume_loss hm hs
  simp only [span,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hh] at lo ⊢
  have v := mul_le_mul_of_nonneg_left hi (show (0:ℝ) ≤ 12/m by positivity)
  unfold allowance
  simp only [div_eq_mul_inv] at lo v ⊢
  linarith only [lo,v]

#print axioms volume_split
#print axioms rel_allowance

end
end Route
