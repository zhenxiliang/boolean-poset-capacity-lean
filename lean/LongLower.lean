import LongExamples
import LongTailGap

/-!
# Uniform lower halves of both estimates in Theorem B
GPT、甄喜亮、胡涵

A single forbidden example witnesses both slacks. The threshold and
multiplicative constants do not depend on the skeleton size.
-/
namespace LongChains
open Real Blocks BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {r m h k : ℕ}

theorem ratio_sq (m k : ℕ) (hm : 0 < m) :
    ((k:ℝ)/√(m:ℝ))^2 = (k:ℝ)^2/m := by
  rw [div_pow,sq_sqrt (by positivity)]

theorem compare_scale (hm : 16 ≤ m) (hh : 4 ≤ h) :
    let z := (half m h:ℝ)/√((m+1:ℕ):ℝ)
    Psi m h ≤ 32*z + 1024*z^2 ∧ min (1:ℝ) ((h:ℝ)/√(m:ℝ)) ≤ 32*z := by
  let u := min h m
  let k := half m h
  have pos : 0 < m := by omega
  have lower : (1:ℝ) ≤ m := by exact_mod_cast pos
  have rt : √((m+1:ℕ):ℝ) ≤ 2*√(m:ℝ) := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity)]
    push_cast
    linarith
  have bound : (u:ℝ) ≤ 16*k := by exact_mod_cast half_comp hm hh
  let y := (u:ℝ)/√(m:ℝ)
  let z := (k:ℝ)/√((m+1:ℕ):ℝ)
  have cmp : y ≤ 32*z := by
    unfold y z
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul bound rt (by positivity) (by positivity)]
  have main : Psi m h ≤ y + y^2 ∧ min (1:ℝ) ((h:ℝ)/√(m:ℝ)) ≤ y := by
    unfold Psi y u
    rcases le_total h m with l|l
    · rw [min_eq_left l,ratio_sq _ _ pos]
      exact ⟨min_le_right _ _,min_le_right _ _⟩
    · rw [min_eq_right l,ratio_sq _ _ pos,sq (m:ℝ),mul_div_cancel_right₀ _ (by positivity)]
      have sq : √(m:ℝ) ≤ (m:ℝ) := (sqrt_le_left (by positivity)).mpr (by nlinarith)
      exact ⟨(min_le_left _ _).trans (le_add_of_nonneg_left (by positivity)),
        (min_le_left _ _).trans ((le_div_iff₀ (by positivity)).mpr (by simpa using sq))⟩
  refine ⟨main.1.trans ?_,main.2.trans cmp⟩
  change y + y^2 ≤ 32*z + 1024*z^2
  exact add_le_add cmp ((pow_le_pow_left₀ (show 0 ≤ y by unfold y; positivity) cmp 2).trans
    (le_of_eq (by ring)))

theorem log_gap_ge (x : ℝ) (hx : 0 < x) (upper : x ≤ 1) :
    1-x ≤ -log x / log 2 := by
  rw [le_div_iff₀ (log_pos (by norm_num))]
  have a : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith [log_le_sub_one_of_pos hx]

/-- Both estimates hold before taking the supremum. -/
theorem witness_slacks (hr : 2 ≤ r) (hm : 256 ≤ m) (hh : 4 ≤ h) :
    let c := Lambda (targetIdx r m h)
    c ∈ failed r m h ∧
    Psi m h ≤ 2097152 * ((r:ℝ)+m-logb 2 c) ∧
    min (1:ℝ) ((h:ℝ)/√(m:ℝ)) ≤ 4096 * (1-c/2^(r+m)) := by
  obtain ⟨hd,star,dim',cap⟩ := target_example hr (show 16 ≤ m by omega) hh
  let c := Lambda (targetIdx r m h)
  have mem : c ∈ failed r m h :=
    ⟨Target r m h,_,_,_,_,inferInstance,_,_,hd,star,dim',rfl⟩
  refine ⟨mem,?_⟩
  let x := c/(2:ℝ)^(r+m)
  let N := m+1
  let k := half m h
  let z := (k:ℝ)/√(N:ℝ)
  have pos : 0 < c := lt_of_lt_of_le (by norm_num) (failed_one mem)
  have px : 0 < x := by unfold x; positivity
  have pN : 256 ≤ N := by unfold N; omega
  have hn : 0 < N := by omega
  have pz : 0 ≤ z := by unfold z; positivity
  have e : z^2 = (k:ℝ)^2/N := ratio_sq N k hn
  obtain ⟨lo,_,hi⟩ := half_spec (show 16 ≤ m by omega) hh
  have fit : k ≤ N := by unfold k N; omega
  have comp : Psi m h ≤ 32*z + 1024*z^2 ∧ min (1:ℝ) ((h:ℝ)/√(m:ℝ)) ≤ 32*z :=
    compare_scale (by omega) hh
  rw [gap_log _ _ pos]
  change Psi m h ≤ 2097152 * (-log x/log 2) ∧
    min (1:ℝ) ((h:ℝ)/√(m:ℝ)) ≤ 4096 * (1-x)
  rcases le_total (k^2) (64*N) with small|large
  · have z8 : z^2 ≤ 64 := by
      rw [e,div_le_iff₀ (by positivity)]
      exact_mod_cast small
    have z1 : z ≤ 8 := by nlinarith only [z8,pz]
    have gain : z ≤ 128*(1-x) := by
      unfold z
      rw [div_le_iff₀ (by positivity),mul_right_comm]
      exact short_fraction pN lo small cap
    have log := log_gap_ge x px (by linarith only [gain,pz])
    exact ⟨by nlinarith only [pz,z1,gain,log,comp.1],by linarith only [gain,comp.2]⟩
  · have z8 : 64 ≤ z^2 := by
      rw [e,le_div_iff₀ (by positivity)]
      exact_mod_cast large
    have z1 : z ≤ z^2 := by nlinarith only [z8,pz]
    obtain ⟨d,g⟩ := long_gaps pN lo fit large px cap
    have gain : z^2 ≤ 16*(-log x/log 2) := by
      rw [e,div_le_iff₀ (by positivity),mul_right_comm]
      exact g
    exact ⟨by nlinarith only [z8,z1,gain,comp.1],
      (min_le_left _ _).trans (by change (1:ℝ) ≤ 4096*(1-x); change 1/2 ≤ 1-x at d; linarith only [d])⟩

theorem theorem_B_lower (hr : 2 ≤ r) (hm : 256 ≤ m) (hh : 4 ≤ h) :
    Psi m h ≤ 2097152 * E r m h ∧
    min (1:ℝ) ((h:ℝ)/√(m:ℝ)) ≤ 4096 * Delta r m h := by
  obtain ⟨mem,bits,fraction⟩ := witness_slacks hr hm hh
  exact ⟨bits.trans (mul_le_mul_of_nonneg_left (gap_le_E mem) (by norm_num)),
    fraction.trans (mul_le_mul_of_nonneg_left (fraction_le_Delta mem) (by norm_num))⟩

#print axioms witness_slacks
#print axioms theorem_B_lower
end
end LongChains
