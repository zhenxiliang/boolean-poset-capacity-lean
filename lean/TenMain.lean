import TenAssign
import TenNormalize
import LongLower
import ProbEstimate

/-! Theorems A and B: uniform in the prefix length and the number and size
of the exterior components. All constants and thresholds are explicit. -/
open Finset BooleanExtensions Blocks Real
open scoped Classical
noncomputable section
namespace Route
set_option maxHeartbeats 1300000
variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I]
    {A : Set P} {idx : A → I} {m r h : ℕ} {g : P → Cube r}
    {w : I → (P → Cube r) → ℝ} {L : ℝ}

theorem theorem_A [Nonempty P] (hd : Decomposition idx h) (hh : 1 ≤ h)
    (len : r ≤ (skeleton A).card-1) (hf : Feasible idx g w L)
    (hm : 1 ≤ m) (slack : (2:ℝ)^45 * Psi m h < (m:ℝ)-logb 2 L) :
    Admits P (r+m) := by
  have floor := unit_floor hf len
  have e : ¬(m < 2^30 ∨ m < 120*h) :=
    fun e => by linarith [automatic hm hh e,logb_nonneg (by norm_num : (1:ℝ)<2) floor]
  push_neg at e
  have space := space_of_small e.1 e.2
  apply packing idx hd hh hf e.1 space
  by_contra! l
  have bound := logb_lt_logb (by norm_num : (1:ℝ)<2) (allowance_pos e.1 space) l
  linarith [log_allowance e.1 hh e.2]

theorem failed_upper (hm : 1 ≤ m) (hh : 1 ≤ h) {x : ℝ} (hx : x ∈ failed r m h) :
    (r:ℝ)+m-logb 2 x ≤ (2:ℝ)^45 * Psi m h := by
  obtain ⟨P,I,po,fp,fi,ne,A,i,hd,hs,fail,rfl⟩ := hx
  have opt := opt_star i
  rw [hs] at opt
  obtain ⟨len,g,w,L,hf,eq⟩ := opt
  rw [eq,capacity_log r (unit_floor hf len)]
  by_contra! h
  exact (not_lt_of_ge (dim_le (theorem_A hd hh len hf hm (by linarith)))) fail

theorem upper_E (hm : 1 ≤ m) (hh : 1 ≤ h) : E r m h ≤ (2:ℝ)^45 * Psi m h :=
  E_le (mul_nonneg (by norm_num) (psi_nonneg m h)) (fun _ => failed_upper hm hh)

theorem upper_Delta (hm : 1 ≤ m) (hh : 1 ≤ h) :
    Delta r m h ≤ (2:ℝ)^46 * min (1:ℝ) ((h:ℝ)/√(m:ℝ)) := by
  apply Delta_le (by positivity)
  intro x hx
  have p : 0 < x := by linarith [failed_one hx]
  have mp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have z := failed_upper hm hh hx
  rcases le_total 1 ((h:ℝ)/√(m:ℝ)) with a|a
  · rw [min_eq_left a]
    exact (sub_le_self _ (by positivity)).trans (by norm_num)
  rw [min_eq_right a]
  have ab : (h:ℝ)^2 / m ≤ (h:ℝ)/√(m:ℝ) := by
    have e : ((h:ℝ)/√(m:ℝ))^2 = (h:ℝ)^2 / m := by rw [div_pow,sq_sqrt mp.le]
    rw [← e,pow_two]
    exact mul_le_of_le_one_right (by positivity) a
  have zz : Psi m h ≤ 2*((h:ℝ)/√(m:ℝ)) :=
    (min_le_right _ _).trans (by linarith)
  exact (frac_log r m p).trans (max_le (by positivity) (by linarith))

theorem theorem_B (hr : 2 ≤ r) (hm : 256 ≤ m) (hh : 4 ≤ h) :
    (Psi m h ≤ 2097152 * E r m h ∧ E r m h ≤ (2:ℝ)^45 * Psi m h) ∧
    (min (1:ℝ) ((h:ℝ)/√(m:ℝ)) ≤ 4096 * Delta r m h ∧
      Delta r m h ≤ (2:ℝ)^46 * min (1:ℝ) ((h:ℝ)/√(m:ℝ))) := by
  have b := LongChains.theorem_B_lower hr hm hh
  exact ⟨⟨b.1, upper_E (by omega) (by omega)⟩,⟨b.2, upper_Delta (by omega) (by omega)⟩⟩

theorem sharp_upper (hm : 2^30 ≤ m) (hh : 1 ≤ h) (hs : span h + 2*edge m ≤ m) :
    Delta r m h ≤ 30*((h-1:ℕ):ℝ)*(m.choose (m/2):ℝ)/(2:ℝ)^m + 16/(m:ℝ) := by
  apply Delta_le (by positivity)
  rintro _ ⟨P,I,po,fp,fi,ne,A,i,hd,hs',fail,rfl⟩
  have opt := opt_star i
  rw [hs'] at opt
  obtain ⟨_,g,w,L,hf,eq⟩ := opt
  have bad : allowance m h < L :=
    lt_of_not_ge fun cap => not_lt_of_ge (dim_le (packing i hd hh hf hm hs cap)) fail
  rw [eq,pow_add,mul_div_mul_left _ _ (by positivity : (2:ℝ)^r ≠ 0)]
  have lo := (rel_allowance hm hh hs).trans bad.le
  have p : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  apply (sub_le_iff_le_add).mpr
  rw [add_right_comm,← add_div]
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  rw [sub_mul,one_mul,div_mul_eq_mul_div]
  linarith

#print axioms theorem_A
#print axioms theorem_B
end Route
