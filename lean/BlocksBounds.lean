import BlocksPack
import SharpMiddle

/-!
# Uniform dimension bounds for bounded components

GPT、甄喜亮、胡涵

C and D give explicit constants in (4) and (5), with K an upper bound
for the size of the enlarged skeleton.
-/
namespace Blocks
open BooleanExtensions Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I]
variable {A : Set P} (idx : A → I) {r m h n K : ℕ}

def C (K h : ℕ) : ℝ := 2 * (((K+1)*(2^K*h) + 2 : ℕ) : ℝ)
def D (K h : ℕ) : ℝ := 2 * C K h / Real.log 2

theorem C_pos (K h) : 0 < C K h := by unfold C; positivity

theorem D_pos (K h) : 0 < D K h :=
  div_pos (mul_pos (by norm_num) (C_pos _ _)) (Real.log_pos (by norm_num))

private theorem middle_bound (hn : n ≤ 2*(m+1)) :
    (m.choose (m/2):ℝ) * √(n:ℝ) ≤ 2 * (2:ℝ)^m := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have h : (m.choose (m/2))^2 * n ≤ (2 * 2^m)^2 := by
    calc
      _ ≤ (m.choose (m/2))^2 * (2*(m+1)) := Nat.mul_le_mul_left _ hn
      _ = 2 * ((m.choose (m/2))^2 * (m+1)) := by ring
      _ ≤ 2 * (2^m)^2 := Nat.mul_le_mul_left _ (SymmetricChains.middle_sq m)
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide)
  exact_mod_cast h

private theorem bound_loss (hr : r ≤ K) (hn : n ≤ 2*(m+1)) (p : 0 < n) :
    ((m.choose (m/2) * ((r+1)*(2^r*h)) + 2 : ℕ) : ℝ) ≤
      (2:ℝ)^m * (C K h / √(n:ℝ)) := by
  let B := (K+1)*(2^K*h) + 2
  let W := m.choose (m/2)
  have small : W * ((r+1)*(2^r*h)) + 2 ≤ B * W := by
    have a : (r+1)*(2^r*h) ≤ (K+1)*(2^K*h) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hr))
    have pw : 0 < W := Nat.choose_pos (by omega)
    have b := Nat.mul_le_mul_right W a
    unfold B
    rw [mul_comm W,add_mul _ 2 W]
    omega
  calc
    _ ≤ ((B*W : ℕ):ℝ) := Nat.cast_le.mpr small
    _ ≤ _ := by
      have pos : 0 < √(n:ℝ) := by positivity
      rw [Nat.cast_mul,← mul_div_assoc,le_div_iff₀ pos,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (middle_bound hn) (Nat.cast_nonneg B)).trans
        (by unfold C B; exact le_of_eq (by ring))

/-- Formula (4), with all constants and the threshold on n explicit. -/
theorem four [Nonempty P] (hd : Decomposition idx h)
    (size : (skeleton A).card ≤ K) (hn : 2*K+2 ≤ n)
    (cap : Lambda idx ≤ (2:ℝ)^n * (1 - C K h / √(n:ℝ))) : dim P ≤ n := by
  obtain ⟨r,hr,g,w,L,hf,e⟩ := attained idx
  have rk : r ≤ K := by omega
  let m := n-r
  have mn : r+m = n := by dsimp [m]; omega
  have hm : 2 ≤ m := by omega
  have hl := load_pos idx hf
  have lr : L ≤ (2:ℝ)^m * (1 - C K h / √(n:ℝ)) := by
    rw [e,← mn,pow_add,mul_assoc] at cap
    rw [mn] at cap
    exact le_of_mul_le_mul_left cap (by positivity)
  let loss := m.choose (m/2) * ((r+1)*(2^r*h)) + 2
  have c : L + (loss:ℝ) ≤ ((2^m:ℕ):ℝ) := by
    have a : (loss:ℝ) ≤ (2:ℝ)^m * (C K h / √(n:ℝ)) :=
      bound_loss rk (by omega) (by omega)
    rw [Nat.cast_pow,Nat.cast_ofNat]
    linarith
  have l : loss ≤ 2^m := Nat.cast_le (α := ℝ) |>.mp (by linarith)
  have room : ⌈L⌉₊ + loss ≤ 2^m := by
    apply Nat.le_sub_iff_add_le l |>.mp
    rw [Nat.ceil_le,Nat.cast_sub l]
    linarith
  rw [← mn]
  exact dim_le (pack idx hd hf hl hm (by rw [add_assoc]; exact room))

private theorem log_mono {x y : ℝ} (p : 0 < x) (e : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log p e) (Real.log_pos (by norm_num)).le

/-- A scalar version of the passage from relative slack to bits of slack. -/
private theorem bit_slack {x y : ℝ} (p : 0 < x) (py : 0 < y)
    (lo : (2*C K h)^2 ≤ y) (yn : y ≤ n)
    (gap : Real.logb 2 x + D K h / √y ≤ n) :
    x ≤ (2:ℝ)^n * (1 - C K h / √(n:ℝ)) := by
  let t := C K h / √(n:ℝ)
  have pn : 0 < (n:ℝ) := lt_of_lt_of_le py yn
  have sp := Real.sqrt_pos.mpr pn
  have two : 2*t ≤ 1 := by
    unfold t
    rw [← mul_div_assoc,div_le_one sp]
    exact Real.le_sqrt_of_sq_le (lo.trans yn)
  have pt : 0 < t := div_pos (C_pos _ _) sp
  have log2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have less : Real.logb 2 x + D K h / √(n:ℝ) ≤ n :=
    (add_le_add_left (div_le_div_of_nonneg_left (D_pos _ _).le (Real.sqrt_pos.mpr py)
      (Real.sqrt_le_sqrt yn)) _).trans gap
  have inc : 2*t ≤ Real.log ((2:ℝ)^n) - Real.log x := by
    have eq : Real.logb 2 x + D K h / √(n:ℝ) =
        (Real.log x + 2*t) / Real.log 2 := by
      unfold Real.logb D t
      field_simp
      ring
    rw [eq,div_le_iff₀ log2] at less
    rw [Real.log_pow]
    linarith
  have a : 1 + 2*t ≤ Real.exp (Real.log ((2:ℝ)^n) - Real.log x) := (add_le_add_left inc 1).trans
    (by rw [add_comm]; exact Real.add_one_le_exp _)
  rw [Real.exp_sub,Real.exp_log (by positivity),Real.exp_log p] at a
  have b := (le_div_iff₀ p).mp a
  have c : 1 ≤ (1+2*t)*(1-t) := by nlinarith
  calc
    x ≤ x * ((1+2*t)*(1-t)) := le_mul_of_one_le_right p.le c
    _ = (1+2*t)*x*(1-t) := by ring
    _ ≤ (2:ℝ)^n * (1-t) := mul_le_mul_of_nonneg_right b (by linarith)

def threshold (K h : ℕ) : ℝ :=
  max ((2*K+2:ℕ):ℝ) (max ((2*C K h)^2) (D K h ^ 2))

/-- Formula (5), with a uniform nonnegative error inside the ceiling and the
two-consecutive-integers consequence. -/
theorem five [Nonempty P] (hd : Decomposition idx h)
    (size : (skeleton A).card ≤ K)
    (large : threshold K h ≤ Real.logb 2 (Fintype.card P)) :
    ⌈Real.logb 2 (Lambda idx)⌉₊ ≤ dim P ∧
    dim P ≤ ⌈Real.logb 2 (Lambda idx) + D K h / √(Real.logb 2 (Fintype.card P))⌉₊ ∧
    ⌈Real.logb 2 (Lambda idx) + D K h / √(Real.logb 2 (Fintype.card P))⌉₊ ≤
       ⌈Real.logb 2 (Lambda idx)⌉₊ + 1 := by
  let y := Real.logb 2 (Fintype.card P)
  let x := Lambda idx
  have pp : (0:ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  obtain ⟨lo,hi⟩ := sandwich idx
  have px : 0 < x := pp.trans_le lo
  obtain ⟨a,b,c⟩ := (show ((2*K+2:ℕ):ℝ) ≤ y ∧ (2*C K h)^2 ≤ y ∧ D K h ^ 2 ≤ y by
    simpa only [threshold,max_le_iff] using large)
  have py : 0 < y := lt_of_lt_of_le (by positivity) a
  have e : y ≤ Real.logb 2 x := log_mono pp lo
  let n := ⌈Real.logb 2 x + D K h / √y⌉₊
  have gap : Real.logb 2 x + D K h / √y ≤ n := Nat.le_ceil _
  have yn : y ≤ n := le_trans e ((le_add_of_nonneg_right
    (div_nonneg (D_pos _ _).le (Real.sqrt_nonneg _))).trans gap)
  refine ⟨Nat.ceil_le.mpr ?_,four idx hd size (n := n) ?_ (bit_slack px py b yn gap),?_⟩
  · rw [Real.logb_le_iff_le_rpow (by norm_num) px,Real.rpow_natCast]
    exact hi
  · exact_mod_cast a.trans yn
  · rw [← Nat.ceil_add_one (py.le.trans e)]
    exact Nat.ceil_mono (add_le_add_left
      ((div_le_one (Real.sqrt_pos.mpr py)).mpr (Real.le_sqrt_of_sq_le c)) _)

#print axioms four
#print axioms five

end
end Blocks
