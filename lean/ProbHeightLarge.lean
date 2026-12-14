import ProbHeight
import ProbEstimate

/-! Appendix A.2 in the range of polynomially large components.
Here the logarithm of the ambient dimension can be absorbed directly. -/
namespace HeightRounding
open Finset BooleanExtensions Real Blocks
open Route (edge)
open scoped Classical
noncomputable section
variable {m h t H s r : ℕ}

theorem volume_decreasing {s' : ℕ} (le : s ≤ s') (space : s' + 2*edge m ≤ m) :
    volume m s' ≤ volume m s := by
  have sub : ranks m s' ⊆ ranks m s := by
    intro i hi
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨a,by omega⟩
  apply le_trans _ (sum_le_sum_of_subset (f := weight m s) sub)
  apply sum_le_sum
  intro j hj
  have b := (mem_Icc.mp hj).2
  exact le_min (min_le_left _ _) (Route.choose_min (by omega) (by omega) (by omega))

theorem upper_width (m : ℕ) : (m.choose (m/2):ℝ) * √(m:ℝ) ≤ (2:ℝ)^m := by
  have b : (m.choose (m/2):ℝ)^2 * (m+1:ℝ) ≤ ((2:ℝ)^m)^2 := by
    exact_mod_cast SymmetricChains.middle_sq m
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).trans b

/-- Comparing with the next multiple of 30 permits reuse of the exact
central band identity from the main theorem. -/
theorem rel_budget (hm : 2^30 ≤ m) (hs : s + 30 + 2*edge m ≤ m) :
    (2:ℝ)^m * (1 - ((s:ℝ)+46)/√(m:ℝ)) ≤ (1-3/(m:ℝ))*volume m s := by
  let a := s/30 + 2
  have l : s ≤ Route.span a := by unfold Route.span a; omega
  have b : Route.span a ≤ s+30 := by unfold Route.span a; omega
  have sp : Route.span a + 2*edge m ≤ m := by omega
  have v : Route.volume m a ≤ volume m s := volume_decreasing l sp
  have p : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have z : (12:ℝ) ≤ m := by exact_mod_cast (by omega : 12 ≤ m)
  have rp := sqrt_pos.mpr p
  have a1 : (1-12/(m:ℝ)) ≤ (1-3/(m:ℝ)) := by
    exact sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) p.le) _
  have a2 : 0 ≤ 1-3/(m:ℝ) := by rw [sub_nonneg,div_le_iff₀ p]; linarith
  have A : 30*((a-1:ℕ):ℝ)*m.choose (m/2) ≤ ((s:ℝ)+30) * (2:ℝ)^m / √(m:ℝ) := by
    have ub : 30*((a-1:ℕ):ℝ) ≤ (s:ℝ)+30 := by exact_mod_cast b
    rw [le_div_iff₀ rp,mul_assoc]
    exact mul_le_mul ub (upper_width m) (by positivity) (by positivity)
  have B : 16*(2:ℝ)^m/m ≤ 16*(2:ℝ)^m/√(m:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) rp (sqrt_le_iff.mpr ⟨p.le,by nlinarith⟩)
  have c : Route.allowance m a ≤ (1-3/(m:ℝ))*volume m s :=
    mul_le_mul a1 (by exact_mod_cast v) (by positivity) a2
  apply le_trans _ ((Route.rel_allowance hm (show 1 ≤ a by unfold a; omega) sp).trans c)
  simp only [div_eq_mul_inv] at A B ⊢
  linarith only [A,B]

theorem clog_bound (hh : 1 ≤ h) :
    1 ≤ logb 2 (2*(h:ℝ)) ∧ (Nat.clog 2 (2*h):ℝ) ≤ 2*logb 2 (2*(h:ℝ)) := by
  have p : 0 < log 2 := log_pos (by norm_num)
  have e : logb 2 2 = 1 := div_self p.ne'
  have b : 1 ≤ logb 2 (2*(h:ℝ)) := by
    rw [←e]
    apply logb_le_logb_of_le (by norm_num) (by norm_num)
    exact_mod_cast (show 2 ≤ 2*h by omega)
  let n := Nat.clog 2 (2*h)
  have np : 0 < n := Nat.clog_pos (by decide) (by omega)
  have q : (2:ℝ)^(n-1) ≤ 2*(h:ℝ) := by
    have a : 2^(n-1) < 2*h := by
      by_contra! ge
      have d : n ≤ n-1 := (Nat.le_pow_iff_clog_le (by decide)).mp ge
      omega
    exact_mod_cast a.le
  have y := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) q
  rw [logb_pow,e,Nat.cast_sub np,Nat.cast_one] at y
  refine ⟨b,?_⟩
  change (n:ℝ) ≤ _
  linarith

theorem radius_bound (hh : 1 ≤ h) (big : m ≤ h^6) :
    (radius m h:ℝ) ≤ 38 * logb 2 (2*(h:ℝ)) := by
  have a : 100*h*m^3 ≤ (2*h)^19 := calc
    _ ≤ 100*h*(h^6)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big 3)
    _ = 100*h^19 := by ring
    _ ≤ (2*h)^19 := by rw [mul_pow];exact Nat.mul_le_mul_right _ (by norm_num)
  have b : radius m h ≤ 19 * Nat.clog 2 (2*h) := by
    apply (Nat.le_pow_iff_clog_le (by decide)).mp
    rw [Nat.mul_comm 19,pow_mul]
    exact a.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have b' : (radius m h:ℝ) ≤ 19 * (Nat.clog 2 (2*h):ℝ) := by exact_mod_cast b
  linarith only [b',(clog_bound hh).2]

variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I] [Nonempty P]
    {A : Set P} (idx : A → I) {g : P → Cube r}
    {w : I → (P → Cube r) → ℝ} {L : ℝ}

theorem appendix_two_large (hd : Decomposition idx h) (hf : Feasible idx g w L)
    (height : ¬OrdRanks.HasChain A (H+1)) (hm : 2^30 ≤ m) (hh : 1 ≤ h)
    (hH : 1 ≤ H) (big : m ≤ h^6)
    (cap : L ≤ (2:ℝ)^m * (1 - 256*H*logb 2 (2*(h:ℝ))/√(m:ℝ))) :
    dim P ≤ r+m := by
  let s := gap (radius m h) H
  let a := logb 2 (2*(h:ℝ))
  have ap : 1 ≤ a := (clog_bound hh).1
  have hp : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hp' : (0:ℝ) ≤ H := by positivity
  have aH : 1 ≤ H*a := one_le_mul_of_one_le_of_one_le hp ap
  have z := radius_bound hh big
  have sg : (s:ℝ) ≤ 76*H*a := by
    unfold s gap
    push_cast
    rw [Nat.cast_sub hH,Nat.cast_one]
    change (radius m h:ℝ) ≤ 38*a at z
    linarith only [mul_le_mul_of_nonneg_right z hp',Nat.cast_nonneg (radius m h) (α:=ℝ)]
  have mp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have rp := sqrt_pos.mpr mp
  have pos : 0 < 1 - 256*H*a/√(m:ℝ) :=
    pos_of_mul_pos_right ((load_pos idx hf).trans_le cap) (by positivity : (0:ℝ) ≤ 2^m)
  have lim := (div_lt_iff₀ rp).mp (sub_pos.mp pos)
  have rle : 4 * √(m:ℝ) ≤ m := by
    have m16 : (16:ℝ) ≤ m := by exact_mod_cast (by omega : 16 ≤ m)
    nlinarith [sq_sqrt mp.le]
  have sg' : 4*(s:ℝ) ≤ m := by linarith
  have b : 4*s ≤ m := by exact_mod_cast sg'
  have t : 4*(radius m h:ℝ) ≤ m := by
    have u : a ≤ H*a := le_mul_of_one_le_left (by linarith) hp
    change (radius m h:ℝ) ≤ 38*a at z
    linarith
  have t' : 4*radius m h ≤ m := by exact_mod_cast t
  have sp : s + 30 + 2*edge m ≤ m := by unfold edge; omega
  apply appendix_one idx hd hf height (by omega) hh (by unfold edge;omega) (by omega)
  refine cap.trans (le_trans ?_ (rel_budget hm sp))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (div_le_div_of_nonneg_right (by change (s:ℝ) + 46 ≤ 256*H*a;linarith) rp.le) _) (by positivity)

#print axioms appendix_two_large
end
end HeightRounding
