import ProbHeightCapacity

/-! Choice of a dyadic depth and estimates for the two symmetric-chain axes. -/
namespace HeightRounding
open Finset Real BooleanExtensions SymmetricChains
open scoped Classical
noncomputable section
variable {m n u H h d : ℕ}

private theorem depth_aux (h : ℕ) (hp : 0 < Box.base h) (hn : Box.base h ^ 3 ≤ n) :
    ∃ d : ℕ, (2^d*Box.base h)^3 ≤ n ∧ n < 8*(2^d*Box.base h)^3 := by
  let S := (range (n+1)).filter fun d => (2^d*Box.base h)^3 ≤ n
  have s : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa using hn⟩
  let d := S.max' ⟨0,s⟩
  have mem : d ∈ S := max'_mem _ _
  refine ⟨d,(mem_filter.mp mem).2,?_⟩
  by_contra! le
  have e : (2^(d+1) * Box.base h)^3 ≤ n := by
    rw [pow_succ' 2 d,mul_assoc,mul_pow]
    exact le
  have b : d+1 < n+1 := by
    have c : 2^(d+1) ≤ 2^(d+1)*Box.base h := Nat.le_mul_of_pos_right _ hp
    have f : 2^(d+1)*Box.base h ≤ (2^(d+1)*Box.base h)^3 := by
      simpa using Nat.pow_le_pow_right (by positivity : 0 < 2^(d+1)*Box.base h)
        (by decide : 1 ≤ 3)
    exact Nat.lt_succ_of_le (Nat.lt_two_pow_self.le.trans (c.trans (f.trans e)))
  have z : d+1 ≤ d := le_max' S _ (mem_filter.mpr ⟨mem_range.mpr b,e⟩)
  omega

theorem depth (hh : 1 ≤ h) (sm : (2*h)^48 ≤ m) (split : m ≤ 4*n) :
    ∃ d : ℕ, let u := 2^d*Box.base h
             u^3 ≤ n ∧ n < 8*u^3 ∧ 8 ≤ u ∧ 3*h ≤ u ∧ h^2 ≤ u := by
  have f : 4 * Box.base h ^ 3 ≤ (2*h)^48 := by
    unfold Box.base
    rw [mul_pow 2 h]
    calc
      _ = (8388608:ℕ) * h^6 := by ring
      _ ≤ _ := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hh (by decide))
  have a : Box.base h ^ 3 ≤ n := by omega
  have p : 0 < Box.base h := by unfold Box.base;positivity
  obtain ⟨d,h1,h2⟩ := depth_aux h p a
  have z : Box.base h ≤ 2^d * Box.base h := Nat.le_mul_of_pos_left _ (by positivity)
  have v : h ≤ h^2 := by simpa using Nat.pow_le_pow_right hh (by decide : 1 ≤ 2)
  unfold Box.base at *
  exact ⟨d,h1,h2,by omega,by omega,by omega⟩

theorem sqrt_factor (split : m ≤ 4*n) : √(m:ℝ) ≤ 2 * √(n:ℝ) := by
  rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity)]
  exact ⟨by positivity,by norm_num;exact_mod_cast split⟩

theorem axis_ratio (split : m ≤ 4*n) (_hn : 0 < n)
    (hn' : n < 8*u^3) (hu : h^2 ≤ u) :
    (h:ℝ) * √(m:ℝ) ≤ 6 * (u:ℝ)^2 := by
  have a : (m:ℝ) ≤ 32 * (u:ℝ)^3 := by exact_mod_cast (show m ≤ 32*u^3 by omega)
  have b : (h:ℝ)^2 ≤ u := by exact_mod_cast hu
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [mul_le_mul b a (Nat.cast_nonneg m) (Nat.cast_nonneg u),
    show (0:ℝ) ≤ (u:ℝ)^4 by positivity]

theorem axis_cost (D : Chains n) (mp : 0 < m) (split : m ≤ 4*n)
    (hu : 8 ≤ u) (fit : u^3 ≤ n) (shift : 3*H ≤ u)
    {K : ℝ} (kn : 1 ≤ K) (kh : (H:ℝ) ≤ K) :
    (2:ℝ)^n * (1 - 134*(K/√(m:ℝ))) ≤ D.length H u := by
  have a : (2:ℝ)^n ≤ (D.length H u:ℝ) + (3*H+64)*(n.choose (n/2):ℝ) := by
    exact_mod_cast D.length_bound hu fit shift
  have b : (n.choose (n/2):ℝ) * √(m:ℝ) ≤ 2*(2:ℝ)^n := by
    apply (mul_le_mul_of_nonneg_left (sqrt_factor split)
      (Nat.cast_nonneg (n.choose (n/2)) : (0:ℝ) ≤ _)).trans
    linarith only [upper_width n]
  have c : ((3:ℝ)*H+64)*(n.choose (n/2):ℝ) ≤ (2:ℝ)^n * (134*(K/√(m:ℝ))) := by
    have p : (0:ℝ) < m := by exact_mod_cast mp
    rw [←mul_div_assoc,←mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc]
    linarith only [mul_le_mul (by linarith : 3*(H:ℝ)+64 ≤ 67*K) b
      (by positivity) (by linarith)]
  linarith only [a,c]

theorem height_correction (mp : 0 < m) (split : m ≤ 4*n)
    (hh : 1 ≤ h) (hu : 8 ≤ u) (hn : u^3 ≤ n)
    (hn' : n < 8*u^3) (hs : h^2 ≤ u)
    {K : ℝ} (kn : 1 ≤ K) (kh : (H:ℝ) ≤ K) :
    (H:ℝ) * (h/(u:ℝ)^2) ≤ 6*(K/√(m:ℝ)) ∧ (h:ℝ) ≤ 2^(n+n:ℕ) * (2*(K/√(m:ℝ))) := by
  have p : (0:ℝ) < m := by exact_mod_cast mp
  have up : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have np : 0 < n := by omega
  constructor
  · rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
    linarith only [mul_le_mul kh (axis_ratio split np hn' hs) (by positivity) (by linarith)]
  · have le : h ≤ n := calc
      _ ≤ h^2 := by simpa using Nat.pow_le_pow_right hh (by decide : 1 ≤ 2)
      _ ≤ u := hs
      _ ≤ u^3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < u) (by decide : 1 ≤ 3)
      _ ≤ n := hn
    have hv : (h:ℝ) ≤ 2^n := by exact_mod_cast le.trans Nat.lt_two_pow_self.le
    have nv : √(n:ℝ) ≤ 2^n := by
      apply le_trans _ (by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le :
        (n:ℝ) ≤ 2^n)
      have nn : (1:ℝ) ≤ n := by exact_mod_cast np
      rw [sqrt_le_iff];exact ⟨by positivity,by nlinarith⟩
    rw [pow_add,←mul_div_assoc,←mul_div_assoc,le_div_iff₀ (by positivity)]
    have b := (sqrt_factor split).trans (mul_le_mul_of_nonneg_left nv (by norm_num : (0:ℝ) ≤ 2))
    linarith only [mul_le_mul hv b (by positivity) (by positivity),
      mul_le_mul_of_nonneg_right kn (show 0 ≤ (2:ℝ)^n*2^n by positivity)]

theorem chart_budget (D : Chains n) (mp : 0 < m) (split : m ≤ 4*n)
    (hh : 1 ≤ h) (Hh : H ≤ h)
    (e : u = 2^d*Box.base h) (hu : 8 ≤ u) (hn : u^3 ≤ n)
    (hn' : n < 8*u^3) (hu' : 3*h ≤ u) (hs : h^2 ≤ u)
    {K : ℝ} (kn : 1 ≤ K) (kh : (H:ℝ) ≤ K) (small : 10000*(K/√(m:ℝ)) < 1) :
    0 < (D.chart h H d hh).area ∧
    (2:ℝ)^(n+n) * (1 - 276*(K/√(m:ℝ))) ≤
      (1 - (H:ℝ)*(h/(u:ℝ)^2)) * (D.chart h H d hh).area - h := by
  have a := axis_cost D mp split hu hn (by omega) kn kh
  obtain ⟨b,c⟩ := height_correction mp split hh hu hn hn' hs kn kh
  let x := K / √(m:ℝ)
  have xp : 0 ≤ x := div_nonneg (by linarith) (by positivity)
  have lo : (2:ℝ)^n * (1 - 134*x) > 0 := mul_pos (by positivity) (by unfold x; linarith)
  rw [Chains.chart_area,←e,pow_add]
  constructor
  · exact pow_pos (lo.trans_le a) 2
  · have a1 := pow_le_pow_left₀ lo.le a 2
    have b1 : 0 ≤ 1-6*x := by unfold x;linarith
    have z := mul_le_mul (sub_le_sub_left b (1:ℝ)) a1 (sq_nonneg _) (by unfold x at b1;linarith)
    have t : (1 - 274*x) ≤ (1-6*x)*(1-134*x)^2 := by
      nlinarith only [mul_nonneg b1 (sq_nonneg x),sq_nonneg x]
    have k := mul_le_mul_of_nonneg_right t (sq_nonneg ((2:ℝ)^n))
    rw [pow_add] at c
    unfold x at k
    linarith only [c,k,z]

end
end HeightRounding
