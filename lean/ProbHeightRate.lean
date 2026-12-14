import ProbHeightUniform
import ProbHeightExample

/-! Quantitative corollaries of the three height estimates. -/
open Finset Real BooleanExtensions Blocks Filter
open scoped Classical Topology
noncomputable section

namespace HeightRounding
open Route (edge)
set_option maxHeartbeats 700000
variable {m h H r : ℕ} {P I : Type} [PartialOrder P] [Fintype P] [Fintype I] [Nonempty P]
    {A : Set P} (idx : A → I) {g : P → Cube r}
    {w : I → (P → Cube r) → ℝ} {L : ℝ}

theorem radius_rate (hm : 8 ≤ m) (hh : 1 ≤ h) :
    1 ≤ logb 2 (h*(m:ℝ)) ∧ (radius m h:ℝ) ≤ 7 * logb 2 (h*(m:ℝ)) := by
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have m1 : (8:ℝ) ≤ m := by exact_mod_cast hm
  have b : (2:ℝ) ≤ h*(m:ℝ) := by nlinarith
  have c : 1 ≤ logb 2 (h*(m:ℝ)) := by
    have q := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num) b
    rwa [show logb 2 2 = 1 from div_self (log_pos (by norm_num : (1:ℝ)<2)).ne'] at q
  have le : 100*h*m^3 ≤ (h*m)^6 := by
    have z : 100 ≤ m^3 := le_trans (by norm_num) (Nat.pow_le_pow_left hm 3)
    have y : h ≤ h^6 := by simpa using Nat.pow_le_pow_right hh (by decide : 1 ≤ 6)
    apply (Nat.mul_le_mul_right (m^3) (Nat.mul_le_mul z y)).trans
    rw [mul_pow]
    exact le_of_eq (by ring)
  let a := radius m h
  by_cases e : 0 < a
  · have k : 2^(a-1) < 100*h*m^3 := by
      by_contra! p
      have q : a ≤ a-1 := (Nat.le_pow_iff_clog_le (by decide)).mp p
      omega
    have v : (2:ℝ)^(a-1) ≤ (h*(m:ℝ))^6 := by exact_mod_cast k.le.trans le
    have l := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) v
    rw [logb_pow,logb_pow,show logb 2 2 = 1 from div_self (log_pos (by norm_num : (1:ℝ)<2)).ne',
      Nat.cast_sub e] at l
    push_cast at l
    exact ⟨c,by change (a:ℝ) ≤ _; linarith⟩
  · have z : radius m h = 0 := by change a = 0;omega
    exact ⟨c,by rw [z,Nat.cast_zero];linarith⟩

theorem appendix_one_rate (hd : Decomposition idx h) (hf : Feasible idx g w L)
    (height : ¬OrdRanks.HasChain A (H+1)) (hm : 2^30 ≤ m) (hh : 1 ≤ h)
    (hH : 1 ≤ H)
    (cap : L ≤ (2:ℝ)^m * (1 - 128*H*logb 2 (h*(m:ℝ))/√(m:ℝ))) :
    dim P ≤ r+m := by
  let a := logb 2 (h*(m:ℝ))
  let s := gap (radius m h) H
  obtain ⟨ha,ht⟩ := radius_rate (by omega : 8 ≤ m) hh
  have hp : (1:ℝ) ≤ H := by exact_mod_cast hH
  have ap : 1 ≤ a := ha
  have aH : a ≤ H*a := le_mul_of_one_le_left (by linarith) hp
  have mp : (16:ℝ) ≤ m := by exact_mod_cast (show 16 ≤ m by omega)
  have rp := sqrt_pos.mpr (by linarith : (0:ℝ) < m)
  have c : 0 < 1 - 128*H*a/√(m:ℝ) :=
    pos_of_mul_pos_right ((load_pos idx hf).trans_le cap) (by positivity : (0:ℝ) ≤ 2^m)
  have lim := (div_lt_iff₀ rp).mp (sub_pos.mp c)
  have r : 4*√(m:ℝ) ≤ m := by nlinarith [sq_sqrt (Nat.cast_nonneg m : (0:ℝ) ≤ _)]
  change (radius m h:ℝ) ≤ 7*a at ht
  have u : (s:ℝ) ≤ 14*H*a := by
    unfold s gap
    push_cast
    rw [Nat.cast_sub hH,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg H : (0:ℝ) ≤ H),
      Nat.cast_nonneg (radius m h) (α:=ℝ)]
  have b : 4*s ≤ m := by exact_mod_cast (show 4*(s:ℝ) ≤ m by linarith)
  have t : 4*radius m h ≤ m := by exact_mod_cast (show 4*(radius m h:ℝ) ≤ m by linarith)
  have sp : s + 30 + 2*edge m ≤ m := by unfold edge;omega
  apply appendix_one idx hd hf height (by omega) hh (by unfold edge;omega) (by omega)
  refine cap.trans (le_trans ?_ (rel_budget hm sp))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (div_le_div_of_nonneg_right (by change (s:ℝ) + 46 ≤ 128*H*a;linarith) rp.le) _) (by positivity)

theorem combined (hd : Decomposition idx h) (hf : Feasible idx g w L)
    (height : ¬OrdRanks.HasChain A (H+1)) (hm : 2^33 ≤ m) (hH : 1 ≤ H) (Hh : H ≤ h)
    (cap : L ≤ (2:ℝ)^m * (1 - 10000*min (h:ℝ) (factor H h)/√(m:ℝ))) :
    dim P ≤ r+m := by
  rcases min_choice (h:ℝ) (factor H h) with e|e
  · rw [e] at cap
    have mp : (16:ℝ) ≤ m := by exact_mod_cast (show 16 ≤ m by omega)
    have rp := sqrt_pos.mpr (by linarith : (0:ℝ) < m)
    have p := pos_of_mul_pos_right ((load_pos idx hf).trans_le cap) (by positivity : (0:ℝ) ≤ 2^m)
    have lim := (div_lt_iff₀ rp).mp (sub_pos.mp p)
    have r : 4*√(m:ℝ) ≤ m := by nlinarith [sq_sqrt (Nat.cast_nonneg m : (0:ℝ) ≤ _)]
    have hv : 120*h ≤ m := by exact_mod_cast (show 120*(h:ℝ) ≤ m by linarith)
    have sp : Route.span h + 2*edge m ≤ m := by unfold Route.span edge;omega
    apply dim_le (Route.packing idx hd (hH.trans Hh) hf (by omega) sp _)
    apply cap.trans
    apply le_trans _ (Route.rel_allowance (by omega) (hH.trans Hh) sp)
    rw [mul_sub,mul_one,mul_div_assoc']
    have m1 : √(m:ℝ) ≤ m := by linarith
    have c : 16*(2:ℝ)^m/m ≤ 16*(2:ℝ)^m/√(m:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) rp m1
    have hi : 1 ≤ (h:ℝ) := by exact_mod_cast hH.trans Hh
    have z : (30*((h-1:ℕ):ℝ))*m.choose (m/2) + 16*(2:ℝ)^m/√(m:ℝ) ≤
        (2:ℝ)^m*(10000*h)/√(m:ℝ) := by
      rw [Nat.cast_sub (hH.trans Hh),Nat.cast_one,←le_sub_iff_add_le,←sub_div,le_div_iff₀ rp]
      linarith only [mul_le_mul_of_nonneg_left (upper_width m) (by linarith : (0:ℝ) ≤ 30*(h-1:ℝ)),
        mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ 2^m),show (0:ℝ) ≤ 2^m by positivity]
    linarith only [c,z]
  · rw [e,factor,←mul_assoc] at cap
    exact appendix_two idx hd hf height hm hH Hh cap

end HeightRounding

namespace WideLayers

theorem comparable_logs {h H η : ℝ} (hh : 2 ≤ h) (p : 0 < H) (ep : 0 < η)
    (le : H ≤ h^(1-η)) : (η/2)*logb 2 (2*h) ≤ logb 2 (h/H) := by
  have hp : 0 < h := by linarith
  have b : (1:ℝ) < 2 := by norm_num
  have l := logb_le_logb_of_le b p le
  rw [logb,logb,log_rpow hp,mul_div_assoc,←logb,←logb] at l
  have a := logb_le_logb_of_le b (by norm_num) hh
  rw [logb_div hp.ne' p.ne',logb_mul (by norm_num) hp.ne']
  linarith only [mul_le_mul_of_nonneg_left a ep.le,l]

theorem polynomial_regime (T W : ℕ → ℕ) {η : ℝ} (ep : 0 < η)
    (ht : ∀ᶠ N in atTop, 2 ≤ T N) (hw : ∀ᶠ N in atTop, 2 ≤ W N)
    (slow : Tendsto (fun N => (gap (T N) (W N):ℝ)/√(N:ℝ)) atTop (𝓝 0))
    (le : ∀ᶠ N in atTop, 2*(T N:ℝ) ≤ (2*(T N:ℝ)*W N)^(1-η)) :
    ∀ᶠ N : ℕ in atTop, (η*√(2/π)/16) * (2*(T N:ℝ)) *
      logb 2 (2*(2*(T N:ℝ)*W N)) / √((N:ℝ)+1) ≤ slack N (T N) (W N) := by
  filter_upwards [ht,hw,le,(appendix_three T W ht hw slow).2.2] with N t w b c
  have tp : (2:ℝ) ≤ T N := by exact_mod_cast t
  have wp : (2:ℝ) ≤ W N := by exact_mod_cast w
  have l := comparable_logs (by nlinarith : 2 ≤ 2*(T N:ℝ)*W N)
    (by linarith : (0:ℝ) < 2*T N) ep b
  refine le_trans ?_ c
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left l (by positivity : (0:ℝ) ≤ √(2/π) * T N)]

#print axioms polynomial_regime
end WideLayers
end
