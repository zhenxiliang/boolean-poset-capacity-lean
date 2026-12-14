import ProbHeightCut
import LongSharp
import LongLimit

/-! First-order asymptotics in Appendix A.3, allowing both the width and the
height to vary with the target dimension. -/
namespace WideLayers
open BooleanExtensions Finset Real Filter SymmetricChains
open LongChains (middle start)
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {N t w g : ℕ}

def slack (N t w : ℕ) :=
  1 - Blocks.Lambda (index t w (copies N t w)) / (2:ℝ)^(N+1)

def normalized (N t w : ℕ) := slack N t w * √((N:ℝ)+1) / (gap t w:ℝ)

theorem gap_pos (ht : 2 ≤ t) (hw : 2 ≤ w) : 0 < gap t w :=
  Nat.mul_pos (by omega) (Nat.clog_pos (by decide) hw)

theorem log_lower (ht : 2 ≤ t) (hw : 2 ≤ w) :
    (2*(t:ℝ)) * logb 2 (2*(t:ℝ)*w / (2*t)) ≤ 4*(gap t w:ℝ) := by
  have tp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have wp : (0:ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have c : (w:ℝ) ≤ 2^(Nat.clog 2 w) := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) w
  have q := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) wp c
  rw [logb_pow,show logb 2 2 = 1 from div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne',
    mul_one] at q
  rw [mul_comm _ (w:ℝ),mul_div_cancel_right₀ _ (by positivity)]
  apply (mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ) ≤ 2*t)).trans
  unfold gap
  exact_mod_cast (show 2*t*Nat.clog 2 w ≤ 4*((t-1)*Nat.clog 2 w) by
    rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (by omega))

private theorem middle_small (tiny : 4*(g:ℝ) ≤ √(N:ℝ)) :
    4 * middle N g ≤ 2^N := by
  have c : middle N g ≤ g*width N := calc
    _ ≤ ∑ _j ∈ LongChains.ranks N g, width N :=
      sum_le_sum (fun _ _ => Nat.choose_le_middle _ _)
    _ = _ := by simp [LongChains.ranks_card]
  have a : (4*g)^2 ≤ N := by
    exact_mod_cast (le_sqrt (by positivity) (by positivity)).mp tiny
  have h : 4 * g * width N ≤ 2 ^ N := by
    have b : (4 * g * width N)^2 ≤ (2^N)^2 := by
      rw [mul_pow,mul_comm]
      exact (Nat.mul_le_mul_left _ (a.trans (Nat.le_succ N))).trans (middle_sq N)
    by_contra! e
    exact not_lt_of_ge b (Nat.pow_lt_pow_left e (by decide))
  linarith only [c,h]

private theorem small_count (hn : 16 ≤ N) (ht : 2 ≤ t) (hw : 2 ≤ w)
    (tiny : 4*(gap t w:ℝ) ≤ √(N:ℝ)) :
    t*w + 2 ≤ 2^(N-N/2) := by
  have b : (4*gap t w)^2 ≤ N := by
    exact_mod_cast (le_sqrt (by positivity) (by positivity)).mp tiny
  have h : 4*gap t w+2 ≤ N := by nlinarith [gap_pos ht hw]
  have t1 : t-1 ≤ gap t w := Nat.le_mul_of_pos_right _ (Nat.clog_pos (by decide) hw)
  have w1 : Nat.clog 2 w ≤ gap t w := Nat.le_mul_of_pos_left _ (by omega)
  have t2 : t ≤ 2^(gap t w) := (show t ≤ gap t w+1 by omega).trans Nat.lt_two_pow_self
  have w2 : w ≤ 2^(gap t w) := (Nat.le_pow_iff_clog_le (by decide)).mpr w1
  have x : t*w ≤ 2^(gap t w+gap t w) := by rw [pow_add];exact Nat.mul_le_mul t2 w2
  have a : 2 ≤ t*w := by nlinarith
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show gap t w+gap t w+1 ≤ N-N/2 by omega))
  rw [pow_succ]
  omega

private theorem slack_bounds (hn : 16 ≤ N) (ht : 2 ≤ t) (hw : 2 ≤ w)
    (tiny : 4*(gap t w:ℝ) ≤ √(N:ℝ)) :
    (middle N (gap t w):ℝ)/2^N - 1/(2:ℝ)^(N/2) ≤ slack N t w ∧
    slack N t w ≤ (gap t w:ℝ)*ratio N := by
  let a := middle N (gap t w)
  let b := threshold N t w
  let M := copies N t w
  have p : 0 < t*w := by
    have : 0 < t := by omega
    have : 0 < w := by omega
    positivity
  have x : b < t*w*M := Nat.lt_mul_div_succ _ p
  have y : t*w*M ≤ b+t*w := by
    unfold M copies
    rw [Nat.mul_add,Nat.mul_one];exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have z : 3*2^(N-2) + a ≤ 2^N := by
    have e : 2^N = 4*2^(N-2) := by
      rw [← show 2+(N-2)=N by omega]
      rw [pow_add];simp [show 2+(N-2)-2=N-2 by omega]
    have l : 4*a ≤ 2^N := middle_small tiny
    omega
  have u : b+a ≤ 2^N := by unfold b threshold a; omega
  have l : 2^N ≤ b+2+a := by unfold b threshold a; omega
  have low : (2:ℝ)^N ≤ t*(w:ℝ)*M+2+a := by exact_mod_cast (show 2^N ≤ t*w*M+2+a by omega)
  have high : (t:ℝ)*w*M+2+a ≤ 2^N + (2:ℝ)^(N-N/2) := by
    have k := small_count hn ht hw tiny
    exact_mod_cast (show t*w*M+2+a ≤ 2^N + 2^(N-N/2) by omega)
  have upper : (a:ℝ) ≤ (gap t w:ℝ)*width N := by
    have c : a ≤ gap t w * width N := calc
      _ ≤ ∑ _j ∈ LongChains.ranks N (gap t w), width N :=
        sum_le_sum (fun _ _ => Nat.choose_le_middle _ _)
      _ = _ := by simp [LongChains.ranks_card]
    exact_mod_cast c
  have eq : slack N t w = 1 - ((t:ℝ)*w*M+2)/2^N := by
    rw [slack,lambda,pow_succ]
    unfold M
    field_simp
    ring
  have rem : 1/(2:ℝ)^(N/2) = (2:ℝ)^(N-N/2)/2^N := by
    rw [div_eq_div_iff (by positivity) (by positivity),←pow_add,Nat.sub_add_cancel (by omega),one_mul]
  rw [eq,rem,ratio,←mul_div_assoc,←sub_div]
  constructor
  · rw [le_sub_iff_add_le,←add_div,div_le_iff₀ (by positivity)]
    unfold a at high
    linarith only [high]
  · rw [sub_le_iff_le_add,←add_div,le_div_iff₀ (by positivity)]
    linarith only [upper,low]

private theorem bounds (hn : 16 ≤ N) (ht : 2 ≤ t) (hw : 2 ≤ w)
    (tiny : 4*(gap t w:ℝ) ≤ √(N:ℝ)) :
    (1-2*((gap t w:ℝ)/√(N:ℝ))^2)*scaled N -
      2*(√((N/2:ℕ):ℝ) / 2^(N/2)) ≤ normalized N t w ∧
    normalized N t w ≤ scaled N := by
  have gp := gap_pos ht hw
  have gn : (0:ℝ) < gap t w := by exact_mod_cast gp
  have g1 : (1:ℝ) ≤ gap t w := by exact_mod_cast gp
  have sq : (4*gap t w)^2 ≤ N := by
    exact_mod_cast (le_sqrt (by positivity) (by positivity)).mp tiny
  have fit : gap t w ≤ N+1 := by nlinarith
  have v := LongChains.center_frac (by omega : 0 < N) fit le_rfl
  have c := slack_bounds hn ht hw tiny
  have p := sqrt_nonneg ((N:ℝ)+1)
  have e : √((N:ℝ)+1) ≤ 2*√((N/2:ℕ):ℝ) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity)]
    refine ⟨by positivity,?_⟩
    norm_num
    exact_mod_cast (show N+1 ≤ 4*(N/2) by omega)
  have r : √((N:ℝ)+1) ≤ 2*√((N/2:ℕ):ℝ)*(gap t w:ℝ) :=
    e.trans (le_mul_of_one_le_right (by positivity) g1)
  rw [normalized,scaled,div_pow,sq_sqrt (by positivity),←mul_div_assoc]
  constructor
  · rw [le_div_iff₀ gn]
    simp only [div_eq_mul_inv] at v c ⊢
    linarith only [mul_le_mul_of_nonneg_right v p,mul_le_mul_of_nonneg_right c.1 p,
      mul_le_mul_of_nonneg_right r (by positivity : (0:ℝ) ≤ ((2:ℝ)^(N/2))⁻¹)]
  · rw [div_le_iff₀ gn]
    linarith only [mul_le_mul_of_nonneg_right c.2 p]

theorem asymptotic (T W : ℕ → ℕ)
    (ht : ∀ᶠ N in atTop, 2 ≤ T N) (hw : ∀ᶠ N in atTop, 2 ≤ W N)
    (slow : Tendsto (fun N => (gap (T N) (W N):ℝ)/√(N:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => normalized N (T N) (W N)) atTop (𝓝 (√(2/π))) := by
  have half : Tendsto (fun N : ℕ => N / 2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨2*b,fun n hn => by omega⟩
  have a := (((slow.pow 2).const_mul 2).const_sub 1).mul middle_limit
  have b := a.sub ((FourChains.sqrt_decay.comp half).const_mul 2)
  norm_num only [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,one_mul] at b
  have mask := slow.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)
  have both : ∀ᶠ N : ℕ in atTop,
      (1-2*((gap (T N) (W N):ℝ)/√(N:ℝ))^2)*scaled N - 2*(√((N/2:ℕ):ℝ)/2^(N/2)) ≤
        normalized N (T N) (W N) ∧ normalized N (T N) (W N) ≤ scaled N := by
    filter_upwards [ht,hw,mask,eventually_ge_atTop 16] with N t w small hn
    exact bounds hn t w (by
      have r : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at small
      linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' b middle_limit
    (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

#print axioms asymptotic
end
end WideLayers
