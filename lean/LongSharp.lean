import LongExamples
import LongGap
import LongMiddle
import SharpLoss

/-! The explicit first-order lower coefficient when h is small compared
to the square root of the suffix length. -/
namespace LongChains
open Finset Real Blocks BooleanExtensions SymmetricChains Filter
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {r m h N d k j : ℕ}

theorem layer_step (lo : N ≤ 2*j+d) (hi : j < N/2) :
    N*N.choose (j+1) ≤ N*N.choose j + 2*d*width N := by
  have ju : N ≤ 2*(N-j) := by omega
  have inc := Nat.choose_le_succ_of_lt_half_left hi
  have mul := Nat.choose_succ_right_eq N j
  have q := Nat.choose_le_middle (j+1) N
  have l : N-j ≤ j+1+d := by omega
  unfold width
  nlinarith only [Nat.mul_le_mul_left (N.choose (j+1)) l, mul, Nat.mul_le_mul_left d q,
    Nat.mul_le_mul_right (N.choose (j+1) - N.choose j) ju,
    Nat.sub_add_cancel inc,congrArg (fun x => N*x) (Nat.sub_add_cancel inc),
    congrArg (fun x => (N-j)*x) (Nat.sub_add_cancel inc)]

theorem layer_near (lo : N ≤ 2*j+d) (hi : j ≤ N/2) :
    N*width N ≤ N*N.choose j + 2*d^2*width N := by
  have path (i : ℕ) (ji : j ≤ i) (iu : i ≤ N/2) :
      N*N.choose i ≤ N*N.choose j + (i-j)*(2*d*width N) := by
    induction i, ji using Nat.le_induction with
    | base => simp
    | succ i ji ih =>
      have e := layer_step (N:=N) (j:=i) (d:=d) (by omega) (by omega)
      rw [show i+1-j=i-j+1 by omega,add_mul,one_mul]
      exact e.trans (by rw [←add_assoc]; exact Nat.add_le_add_right (ih (by omega)) _)
  apply (path _ hi le_rfl).trans
  apply Nat.add_le_add_left
  exact (Nat.mul_le_mul_right _ (show N/2-j ≤ d by omega)).trans (le_of_eq (by ring))

theorem central_estimate (fit : d ≤ N+1) :
    N*d*width N ≤ N*middle N d + 2*d^3*width N := by
  have each (j) (hj : j ∈ ranks N d) :
      N*width N ≤ N*N.choose j + 2*d^2*width N := by
    simp only [ranks,start,mem_Ico] at hj
    by_cases b : j ≤ N/2
    · exact layer_near (by omega) b
    · rw [← Nat.choose_symm (show j ≤ N by omega)]
      exact layer_near (by omega) (by omega)
  have s := sum_le_sum each
  rw [sum_const,sum_add_distrib,sum_const,ranks_card,smul_eq_mul,smul_eq_mul,←mul_sum] at s
  change d * (N * width N) ≤ N * middle N d + d * (2*d^2*width N) at s
  nlinarith only [s]

theorem center_frac (hn : 0 < N) (fit : d ≤ N+1) (bound : d ≤ h) :
    (1-2*(h:ℝ)^2/N) * ratio N * d ≤ (middle N d:ℝ)/2^N := by
  have c : N*d*width N ≤ N*middle N d + 2*h^2*d*width N := by
    apply (central_estimate fit).trans
    apply Nat.add_le_add_left
    rw [show 2*d^3*width N = 2*d^2*d*width N by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)))
  have p : (N:ℝ)*d*width N ≤ N*(middle N d:ℝ) + 2*(h:ℝ)^2*d*width N := by exact_mod_cast c
  unfold ratio
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right p (show (0:ℝ) ≤ 2^N by positivity)]

theorem delta_finite (hr : 2 ≤ r) (hh : 4 ≤ h) (fit : h ≤ m+1) :
    ((1-2*(h:ℝ)^2/((m+1:ℕ):ℝ)) * ratio (m+1) - 4/2^(m+1)) * ((h/2-1:ℕ):ℝ)
      ≤ Delta r m h := by
  let k := h/2
  let d := k-1
  let M := copies (m+1) k
  have pos : 0 < k := by unfold k; omega
  have size : d ≤ m+2 := by unfold d k; omega
  have mem : Lambda (index (r-2) k M 0 true) ∈ failed r m h :=
    ⟨P (r-2) k M 0,_,_,_,_,inferInstance,_,_,components _ _ _ _ (by unfold k; omega) (by omega),
      (star_exact _ _ _ _).trans (Nat.sub_add_cancel hr),just_over hr pos size,rfl⟩
  apply le_trans _ (fraction_le_Delta mem)
  have lo := center_frac (N:=m+1) (by omega) size (show d ≤ h by unfold d k; omega)
  have b : ((k:ℝ)+2)/2^(m+1) ≤ 4/(2:ℝ)^(m+1) * d := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show k+2 ≤ 4*d by unfold d k; omega)
  have up := ratio_upper hr pos (m:=m) size
  unfold d k M at *
  linarith only [lo,b,up]

theorem width_limit :
    Tendsto (fun n : ℕ => √(n:ℝ)*ratio n) atTop (𝓝 (√(2/π))) := by
  have a := (tendsto_one_div_add_atTop_nhds_zero_nat.const_sub 1).sqrt.mul middle_limit
  rw [sub_zero,sqrt_one,one_mul] at a
  apply a.congr'
  apply Eventually.of_forall
  intro n
  have e : 1-1/((n:ℝ)+1) = n/((n:ℝ)+1) := by field_simp
  dsimp only
  rw [e,sqrt_div (by positivity),scaled,←mul_assoc,div_mul_cancel₀ _ (by positivity)]

/-- Uniform in r, for every sequence h = o(√m), including bounded h. -/
theorem explicit_lower (H : ℕ → ℕ) (hh : ∀ᶠ m in atTop, 4 ≤ H m)
    (slow : Tendsto (fun m : ℕ => (H m:ℝ)/√(m:ℝ)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, 2 ≤ r →
      (√(2/π) - ε) * ((H m/2-1:ℕ):ℝ) / √((m+1:ℕ):ℝ) ≤ Delta r m (H m) := by
  have tiny : Tendsto (fun m => (H m:ℝ)^2 / ((m+1:ℕ):ℝ)) atTop (𝓝 0) := by
    have sq := slow.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at sq
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds sq
    · exact Eventually.of_forall fun _ => by positivity
    · filter_upwards [eventually_ge_atTop 1] with m hm
      rw [ratio_sq_aux m (H m)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by push_cast; linarith)
  have bound := (((tiny.const_mul 2).const_sub 1).mul
    (width_limit.comp (tendsto_add_atTop_nat 1))).sub
    ((FourChains.sqrt_decay.comp (tendsto_add_atTop_nat 1)).const_mul 4)
  rw [mul_zero,sub_zero,one_mul,mul_zero,sub_zero] at bound
  filter_upwards [hh,tiny.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    bound.eventually (lt_mem_nhds (sub_lt_self _ he))] with m hm sm bm
  intro r hr
  have hn : 0 < ((m+1:ℕ):ℝ) := by positivity
  have size : H m ≤ m+1 := by
    have j := (div_lt_iff₀ hn).mp sm
    rw [one_mul] at j
    have q : (H m)^2 < m+1 := by exact_mod_cast j
    nlinarith
  apply le_trans _ (delta_finite hr hm size)
  rw [div_le_iff₀ (by positivity)]
  simp only [Function.comp_apply] at bm
  apply le_trans (mul_le_mul_of_nonneg_right bm.le (Nat.cast_nonneg (α:=ℝ) (H m/2-1)))
  exact le_of_eq (by ring)
where
  ratio_sq_aux (m k : ℕ) : ((k:ℝ)/√(m:ℝ))^2 = (k:ℝ)^2/m := by
    rw [div_pow,sq_sqrt (by positivity)]

#print axioms central_estimate
#print axioms explicit_lower
end
end LongChains
