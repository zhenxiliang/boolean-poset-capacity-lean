import ProbEstimateBand

/-! An exponential lower bound on a window of floor(sqrt m) consecutive
starting ranks. The step bound is proved directly from Pascal ratios. -/
namespace Route
open Finset Real LongChains
noncomputable section
variable {m h i j D : ℕ}

/-- One step toward the central rank, with a uniform exponent for the window. -/
private theorem one_step (hm : 0 < m) (hj : j ≤ m/2) (h4 : m ≤ 4*j)
    (hd : m ≤ 2*j + 2*D) :
    (m.choose (j+1):ℝ) ≤ m.choose j * exp (8*(D:ℝ)/m) := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have j4 : (m:ℝ) ≤ 4*j := by exact_mod_cast h4
  have jd : (m:ℝ) ≤ 2*j + 2*D := by exact_mod_cast hd
  have eq : (m.choose (j+1):ℝ) * ((j:ℝ)+1) = m.choose j * ((m:ℝ)-j) := by
    rw [←Nat.cast_sub (show j ≤ m by omega)]
    exact_mod_cast Nat.choose_succ_right_eq m j
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < j+1 by positivity)
  rw [eq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity))
  rw [add_mul,div_mul_eq_mul_div,one_mul,←sub_le_iff_le_add,le_div_iff₀ mp]
  linarith only [mul_le_mul_of_nonneg_right jd mp.le,
    mul_le_mul_of_nonneg_left j4 (Nat.cast_nonneg D : (0:ℝ) ≤ D),
    (Nat.cast_nonneg D : (0:ℝ) ≤ D)]

theorem reverse_ratio (hm : 0 < m) (hi : m ≤ 4*i) (ij : i ≤ j) (hj : j ≤ m/2)
    (hd : m ≤ 2*i + 2*D) :
    (m.choose j:ℝ) ≤ m.choose i * exp ((j-i:ℕ) * (8*(D:ℝ)/m)) := by
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    apply (one_step (D := D) (j := j) hm (by omega) (by omega) (by omega)).trans
    apply (mul_le_mul_of_nonneg_right (ih (by omega)) (exp_pos _).le).trans
    rw [mul_assoc, ←exp_add, show j+1-i = j-i+1 by omega,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]

private theorem sqrt_eighth (hm : 2^30 ≤ m) : 16*m.sqrt ≤ m := by
  have b : 16 ≤ m.sqrt := Nat.le_sqrt.mpr (by omega)
  exact (Nat.mul_le_mul_right _ b).trans (Nat.sqrt_le m)

private theorem window (hm : 2^30 ≤ m) (hs : 120*h ≤ m) :
    ∃ i : ℕ, m ≤ 4*i ∧ i ≤ m/2 ∧ m/2 + 1 - i ≤ 15*h + m.sqrt + 2 ∧
      m.sqrt * m.choose i ≤ volume m h := by
  have sq := sqrt_eighth hm
  let i := (m-span h)/2 - m.sqrt
  have a : m ≤ 4*i ∧ i ≤ m/2 ∧ m/2 + 1 - i ≤ 15*h + m.sqrt + 2 := by
    unfold i span; omega
  refine ⟨i,a.1,a.2.1,a.2.2,?_⟩
  let S := Ico i (i + m.sqrt)
  have sub : S ⊆ starts m h := by
    intro j hj
    obtain ⟨b,c⟩ := mem_Ico.mp hj
    apply mem_Icc.mpr
    unfold edge
    unfold i span at *
    omega
  have low (j : ℕ) (hj : j ∈ S) : m.choose i ≤ weight m h j := by
    obtain ⟨b,c⟩ := mem_Ico.mp hj
    have le : 2*j + span h ≤ m := by unfold i span at *; omega
    exact le_min (choose_middle b (by omega)) (choose_middle (by omega) (by omega))
  calc
    _ = ∑ _j ∈ S, m.choose i := by simp [S]
    _ ≤ ∑ j ∈ S, weight m h j := sum_le_sum low
    _ ≤ _ := sum_le_sum_of_subset sub

private theorem width_floor (hm : 2^30 ≤ m) :
    2^m ≤ 32*m.sqrt * m.choose (m/2) := by
  have u := middle_mass (N := m) (d := 1) (by omega) (by omega) (by omega)
  simpa [middle,RankCut.band,start,Nat.Ico_succ_singleton] using u

/-- The allowance in the range h ≥ sqrt(m)/100 loses at most a constant
multiple of h²/m in its natural logarithm. -/
theorem wide_allowance (hm : 2^30 ≤ m) (hs : 120*h ≤ m)
    (hb : √(m:ℝ) ≤ 100*h) :
    (2:ℝ)^m ≤ allowance m h * exp (800000*(h:ℝ)^2/m) := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have m24 : (24:ℝ) ≤ m := by exact_mod_cast (show 24 ≤ m by omega)
  have sq : (m.sqrt:ℝ) ≤ √(m:ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity),sq]
    exact_mod_cast Nat.sqrt_le m
  have hs' : m.sqrt ≤ 100*h := by exact_mod_cast sq.trans hb
  have hh : 1 ≤ h := by
    have : 1 ≤ m.sqrt := Nat.le_sqrt.mpr (by omega)
    omega
  obtain ⟨i,h4,hj,hd,v⟩ := window hm hs
  let D := m/2 + 1 - i
  have d : (D:ℝ) ≤ 120*(h:ℝ) := by exact_mod_cast (show D ≤ 120*h by unfold D; omega)
  let u := ((m/2-i:ℕ):ℝ) * (8*(D:ℝ)/m)
  have j : (m.choose (m/2):ℝ) ≤ m.choose i * exp u :=
    reverse_ratio (D := D) (by omega) h4 hj le_rfl (by unfold D; omega)
  have bound : (2:ℝ)^m ≤ 32 * (volume m h:ℝ) * exp u := calc
    _ ≤ 32 * (m.sqrt:ℝ) * m.choose (m/2) := by exact_mod_cast width_floor hm
    _ ≤ 32 * (m.sqrt:ℝ) * (m.choose i * exp u) :=
      mul_le_mul_of_nonneg_left j (by positivity)
    _ = 32 * ((m.sqrt:ℝ) * m.choose i) * exp u := by ring
    _ ≤ _ := by
      have v' : (m.sqrt:ℝ) * (m.choose i:ℝ) ≤ volume m h := by exact_mod_cast v
      gcongr
  have half : (1:ℝ)/2 ≤ 1 - 12/m := by
    have a : (12:ℝ)/m ≤ 1/2 := by rw [div_le_div_iff₀ mp (by norm_num)]; linarith
    linarith
  have al : 32 * (volume m h:ℝ) ≤ allowance m h * exp 64 := by
    unfold allowance
    have a := mul_le_mul_of_nonneg_right half (Nat.cast_nonneg (volume m h) :
      (0:ℝ) ≤ volume m h)
    have b : (64:ℝ) ≤ exp 64 := by linarith [add_one_le_exp 64]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul a b (by norm_num)
      (le_trans (by positivity) a))
  have ex : 64+u ≤ 800000*(h:ℝ)^2/m := by
    have b : (m:ℝ) ≤ (100*(h:ℝ))^2 := (sqrt_le_iff.mp hb).2
    have j' : ((m/2-i:ℕ):ℝ) ≤ D := by exact_mod_cast (show m/2-i ≤ D by unfold D;omega)
    have q := mul_le_mul (j'.trans d) d (by positivity) (by positivity)
    unfold u
    rw [←mul_div_assoc,le_div_iff₀ mp,add_mul,div_mul_cancel₀ _ mp.ne']
    linarith
  apply bound.trans
  apply (mul_le_mul_of_nonneg_right al (exp_pos _).le).trans
  rw [mul_assoc,←exp_add]
  have pos : 0 ≤ allowance m h := mul_nonneg (by linarith) (by positivity)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ex) pos

end
end Route
