import LongBand

/-!
# Largest layers and lower mass of shorter central intervals
GPT、甄喜亮、胡涵

For the order-of-magnitude lower bound it suffices to compare the average
layer size with that in a wider central interval of known concentration.
-/
namespace LongChains
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
variable {N d t k : ℕ}

theorem ranks_card (N d : ℕ) : (ranks N d).card = d := by
  simp [ranks]

theorem ranks_mono (le : d ≤ t) (fit : t ≤ N+1) : ranks N d ⊆ ranks N t := by
  intro j hj
  simp only [ranks,start,mem_Ico] at *
  omega

theorem choose_inc {i j : ℕ} (l : i ≤ j) (u : j ≤ N/2) :
    N.choose i ≤ N.choose j := by
  induction j, l using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem choose_inside {j : ℕ} (fit : d ≤ N+1) (hj : j ∈ ranks N d) :
    N.choose (start N d) ≤ N.choose j := by
  simp only [ranks,mem_Ico,start] at hj
  unfold start
  by_cases l : j ≤ N/2
  · exact choose_inc hj.1 l
  · rw [←Nat.choose_symm (show j ≤ N by omega)]
    exact choose_inc (by omega) (by omega)

theorem choose_outside {j : ℕ} (hd : 0 < d) (fit : d ≤ N+1)
    (hj : j ∉ ranks N d) (h : j ≤ N) : N.choose j ≤ N.choose (start N d) := by
  simp only [ranks,mem_Ico,start] at hj
  unfold start
  by_cases l : j ≤ N/2
  · exact choose_inc (by omega) (by omega)
  · rw [←Nat.choose_symm h]
    exact choose_inc (by omega) (by omega)

/-- This convention for an interval of d central ranks really maximizes
    the total number of vertices among all choices of d ranks. -/
theorem middle_largest (fit : d ≤ N+1) (S : Finset ℕ) (sub : S ⊆ range (N+1))
    (size : S.card = d) : ∑ i ∈ S, N.choose i ≤ middle N d := by
  by_cases hd : 0 < d
  · let T := ranks N d
    let w := N.choose (start N d)
    have x := sum_sdiff (f:=N.choose) (inter_subset_left (s₁:=S) (s₂:=T))
    have y := sum_sdiff (f:=N.choose) (inter_subset_right (s₁:=S) (s₂:=T))
    have e : (S \ (S ∩ T)).card = (T \ (S ∩ T)).card := by
      have a := card_sdiff_add_card_eq_card (inter_subset_left (s₁:=S) (s₂:=T))
      have b := card_sdiff_add_card_eq_card (inter_subset_right (s₁:=S) (s₂:=T))
      have c : T.card = d := ranks_card _ _
      omega
    have low : ∑ i ∈ S \ (S ∩ T), N.choose i ≤ ∑ _i ∈ S \ (S ∩ T), w := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi,no⟩ := mem_sdiff.mp hi
      exact choose_outside hd fit (fun h => no (mem_inter.mpr ⟨hi,h⟩))
        (Nat.le_of_lt_succ (mem_range.mp (sub hi)))
    have high : ∑ _i ∈ T \ (S ∩ T), w ≤ ∑ i ∈ T \ (S ∩ T), N.choose i :=
      sum_le_sum fun _ hi => choose_inside fit (mem_sdiff.mp hi).1
    rw [sum_const,e] at low
    rw [sum_const] at high
    change _ ≤ ∑ i ∈ T, N.choose i
    omega
  · rw [card_eq_zero.mp (show S.card=0 by omega),sum_empty]
    exact Nat.zero_le _

theorem middle_average (hd : 0 < d) (le : d ≤ t) (fit : t ≤ N+1) :
    d * middle N t ≤ t * middle N d := by
  let w := N.choose (start N d)
  have size : (ranks N t \ ranks N d).card = t-d := by
    have w := card_sdiff_add_card_eq_card (ranks_mono le fit)
    rw [ranks_card,ranks_card] at w
    omega
  have low : ∑ _i ∈ ranks N d, w ≤ middle N d :=
    sum_le_sum fun _ hi => choose_inside (le.trans fit) hi
  rw [sum_const,ranks_card,smul_eq_mul] at low
  have upper : ∑ i ∈ ranks N t \ ranks N d, N.choose i ≤
      ∑ _i ∈ ranks N t \ ranks N d, w := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hi,out⟩ := mem_sdiff.mp hi
    exact choose_outside hd (le.trans fit) out
      (Nat.le_of_lt_succ (mem_range.mp (ranks_sub fit hi)))
  rw [sum_const,size,smul_eq_mul] at upper
  have e := sum_sdiff (f:=N.choose) (ranks_mono le fit)
  change _ + middle N d = middle N t at e
  have ineq : middle N t ≤ (t-d)*w + middle N d := by omega
  calc
    _ ≤ d * ((t-d)*w + middle N d) := Nat.mul_le_mul_left _ ineq
    _ = (t-d)*(d*w) + d*middle N d := by ring
    _ ≤ (t-d)*middle N d + d*middle N d := Nat.add_le_add_right (Nat.mul_le_mul_left _ low) _
    _ = _ := by rw [←add_mul,Nat.sub_add_cancel le]

theorem broad (hn : 256 ≤ N) :
    16*N.sqrt ≤ N+1 ∧ 64*N ≤ (16*N.sqrt)^2 := by
  have a := Nat.sqrt_le' N
  have b := Nat.lt_succ_sqrt N
  have c : 16 ≤ N.sqrt := Nat.le_sqrt'.mpr hn
  constructor <;> nlinarith

theorem broad_mass (hn : 256 ≤ N) :
    2^N ≤ 2 * middle N (16*N.sqrt) := by
  let t := 16*N.sqrt
  obtain ⟨fit,sq⟩ := broad hn
  have pos : 0 < N := by omega
  have big : 3 ≤ (t:ℝ)^2/(2*N) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show 3*(2*N) ≤ t^2 by unfold t; omega)
  have e : 4 ≤ exp ((t:ℝ)^2/(2*N)) := by linarith [add_one_le_exp ((t:ℝ)^2/(2*N))]
  have u : (tails N t : ℝ) ≤ (2:ℝ)^N / 2 := by
    apply le_trans (tail_bound pos fit)
    rw [exp_neg,←mul_assoc,←div_eq_mul_inv]
    rw [div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ) < 2)]
    nlinarith only [mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 2^N by positivity)]
  have v : 2*tails N t ≤ 2^N := by
    have v : 2*(tails N t : ℝ) ≤ 2^N := by linarith
    exact_mod_cast v
  unfold tails t at v
  omega

theorem middle_mass (hn : 256 ≤ N) (hd : 0 < d) (short : d^2 ≤ 64*N) :
    d * 2^N ≤ 32*N.sqrt * middle N d := by
  obtain ⟨fit,sq⟩ := broad hn
  have le : d ≤ 16*N.sqrt := by nlinarith
  calc
    _ ≤ d*(2*middle N (16*N.sqrt)) := Nat.mul_le_mul_left _ (broad_mass hn)
    _ = 2*(d*middle N (16*N.sqrt)) := by ring
    _ ≤ 2*(16*N.sqrt*middle N d) := Nat.mul_le_mul_left _ (middle_average hd le fit)
    _ = _ := by ring

#print axioms middle_largest
#print axioms middle_mass
end
end LongChains
