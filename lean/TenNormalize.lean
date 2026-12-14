import TenLoss
import LongGap
import TenBudget

/-! Normalization of capacity and slack. The length restriction in the LP
is explicit, including the empty skeleton. -/
open Finset BooleanExtensions Blocks Real
open scoped Classical
noncomputable section
namespace Route
set_option maxHeartbeats 1300000
variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I]
    {A : Set P} {idx : A → I} {m r h b : ℕ} {g : P → Cube r}
    {w : I → (P → Cube r) → ℝ} {L : ℝ}

theorem unit_floor [Nonempty P] (hf : Feasible idx g w L) (len : r ≤ (skeleton A).card-1) :
    1 ≤ L := by
  by_cases hr : r = 0
  · have lo : (1:ℝ) ≤ Fintype.card P := by exact_mod_cast Fintype.card_pos (α:=P)
    have a := lo.trans (lower idx (c:=2^r*L) ⟨r,len,g,w,L,hf,rfl⟩)
    simpa [hr] using a
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (skeleton A).card by omega)
  have lo : 1 ≤ occupied A g (g z) := by
    unfold occupied
    exact_mod_cast (show 1 ≤ ((skeleton A).filter fun y => g y = g z).card from
      card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩)
  have nn : 0 ≤ load (demand idx) w (g z) :=
    sum_nonneg fun i _ => sum_nonneg fun f _ => mul_nonneg (hf.prob.1 _ _) (Nat.cast_nonneg _)
  exact lo.trans ((le_add_of_nonneg_right nn).trans (hf.bound _))

theorem capacity_log (r : ℕ) (h : 1 ≤ L) :
    logb 2 (2^r * L) = r + logb 2 L := by
  rw [logb_mul (by positivity) (by linarith),logb_pow]
  have e : logb 2 2 = 1 := div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [e,mul_one]

theorem log_ceiling [Nonempty P] (idx : A → I) :
    ⌈logb 2 (Lambda idx)⌉₊ ≤ dim P := by
  have p := (show (0:ℝ) < Fintype.card P from Nat.cast_pos.mpr Fintype.card_pos).trans_le
    (sandwich idx).1
  rw [Nat.ceil_le,logb_le_iff_le_rpow (by norm_num) p,rpow_natCast]
  exact (sandwich idx).2

theorem star_le_log [Nonempty P] (op : OptAt idx r) :
    (r:ℝ) ≤ logb 2 (Lambda idx) := by
  obtain ⟨le,g,w,L,hf,eq⟩ := op
  have p := unit_floor hf le
  rw [eq,capacity_log _ p]
  exact le_add_of_nonneg_right (logb_nonneg (by norm_num) p)

theorem independent_exact [Nonempty P] (hd : Decomposition idx 1) :
    dim P = ⌈logb 2 (Lambda idx)⌉₊ := by
  have op := opt_star idx
  let n := ⌈logb 2 (Lambda idx)⌉₊
  have le : rStar idx ≤ n := by
    exact_mod_cast (star_le_log op).trans (Nat.le_ceil _)
  have p := (show (0:ℝ) < Fintype.card P from Nat.cast_pos.mpr Fintype.card_pos).trans_le
    (sandwich idx).1
  have cap : Lambda idx ≤ (2:ℝ)^n := by
    rw [← rpow_natCast,← logb_le_iff_le_rpow (by norm_num) p]
    exact Nat.le_ceil _
  have he : rStar idx + (n-rStar idx) = n := by omega
  have b := one_exact idx hd op (b:=n-rStar idx) (by rw [he];exact cap)
  rw [he] at b
  exact le_antisymm b (log_ceiling _)

/-- The dyadic encoding uses exactly the ceiling in the statement, even
when the capacity is an exact power of two. -/
theorem dyadic_iff [Nonempty P] (idx : A → I) (n : ℕ) :
    ⌈logb 2 (Lambda idx)⌉₊ = n ↔ Lambda idx ≤ (2:ℝ)^n ∧
      (0 < n → (2:ℝ)^(n-1) < Lambda idx) := by
  have p := (show (0:ℝ) < Fintype.card P from Nat.cast_pos.mpr Fintype.card_pos).trans_le
    (sandwich idx).1
  have le (j : ℕ) : ⌈logb 2 (Lambda idx)⌉₊ ≤ j ↔ Lambda idx ≤ (2:ℝ)^j := by
    rw [Nat.ceil_le,logb_le_iff_le_rpow (by norm_num) p,rpow_natCast]
  simp only [← le n,← not_le,← le (n-1)]
  omega

theorem psi_nonneg (m h) : 0 ≤ Psi m h := by unfold Psi;positivity

theorem automatic (hm : 1 ≤ m) (hh : 1 ≤ h) (e : m < 2^30 ∨ m < 120*h) :
    (m:ℝ) ≤ (2:ℝ)^45 * Psi m h := by
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hp : (1:ℝ) ≤ h := by exact_mod_cast hh
  unfold Psi
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min (le_mul_of_one_le_left mp.le (by norm_num)) ?_
  rcases e with small|big
  · have up : (m:ℝ) < 2^30 := by exact_mod_cast small
    have sq : √(m:ℝ) ≤ 2^15 := (sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity : 0 ≤ (h:ℝ)^2/m)) (by positivity : 0 ≤ (2:ℝ)^45))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul up.le sq (sqrt_nonneg _) (by norm_num)]
  · have up : (m:ℝ) < 120*h := by exact_mod_cast big
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity : 0 ≤ (h:ℝ)/√(m:ℝ))) (by positivity : 0 ≤ (2:ℝ)^45))
    rw [← mul_div_assoc,le_div_iff₀ mp]
    nlinarith [pow_le_pow_left₀ mp.le up.le 2]

theorem space_of_small (hm : 2^30 ≤ m) (e : 120*h ≤ m) :
    span h + 2*edge m ≤ m := by unfold span edge;omega

theorem frac_log {x : ℝ} (r m : ℕ) (p : 0 < x) :
    1-x/(2:ℝ)^(r+m) ≤ max 0 ((r:ℝ)+m-logb 2 x) := by
  by_cases h : 1 ≤ x/(2:ℝ)^(r+m)
  · exact (sub_nonpos.mpr h).trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  rw [gap_log _ _ p,le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  have a := log_le_sub_one_of_pos (by positivity : 0 < x/(2:ℝ)^(r+m))
  have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith

end Route
