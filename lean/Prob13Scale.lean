import ProbMatching
import TenJump
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Optional step length 13. The twentieth root allows all rates to be
verified using integer exponents. -/
namespace Step13
open Finset Real TestRounding Filter BooleanExtensions
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 900000

def root (m : ℕ) := (m:ℝ)^(1/20:ℝ)
def eps (m : ℕ) := 1/(root m)^32
def loss (m : ℕ) := 1/(root m)^12
def d (m : ℕ) := ⌈(root m)^85⌉₊
def D (m : ℕ) : ℝ := (d m:ℝ)^3

variable {m n k : ℕ}
def Big (m : ℕ) := 2^30 ≤ m ∧ 2^20 ≤ root m

theorem power (m : ℕ) (i : ℕ) : (root m)^i = (m:ℝ)^((i:ℝ)/20) := by
  rw [root,←rpow_mul_natCast (by positivity)]
  congr 1;ring

theorem root_eq (m : ℕ) : (root m)^20 = m := by
  rw [power]; norm_num

theorem loss_eq (m : ℕ) : loss m = (m:ℝ)^(-(3/5:ℝ)) := by
  rw [loss,power,rpow_neg (by positivity),one_div];norm_num

theorem eps_eq (m : ℕ) : eps m = (m:ℝ)^(-(8/5:ℝ)) := by
  rw [eps,power,rpow_neg (by positivity),one_div];norm_num

theorem d_eq (m : ℕ) : d m = ⌈(m:ℝ)^(17/4:ℝ)⌉₊ := by
  rw [d,power];norm_num

theorem root_tends : Tendsto root atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (b^20)] with m h
  by_contra! l
  have p : 0 ≤ root m := by unfold root;positivity
  have q := pow_lt_pow_left₀ l p (by decide : (20:ℕ) ≠ 0)
  rw [root_eq] at q
  exact not_lt_of_ge h q

theorem big_eventually : ∀ᶠ m : ℕ in atTop, Big m :=
  (eventually_ge_atTop _).and (root_tends.eventually_ge_atTop _)

theorem Big.large (h : Big m) : 512 ≤ root m := le_trans (by norm_num) h.2
theorem Big.pos (h : Big m) : 0 < root m := by linarith [h.large]
theorem Big.one (h : Big m) : 1 ≤ root m := by linarith [h.large]
theorem Big.mp (h : Big m) : 0 < (m:ℝ) := by rw [←root_eq m]; exact pow_pos h.pos _
theorem Big.eps_pos (h : Big m) : 0 < eps m := one_div_pos.mpr (pow_pos h.pos _)
theorem Big.loss_pos (h : Big m) : 0 < loss m := one_div_pos.mpr (pow_pos h.pos _)
theorem Big.eps_small (h : Big m) : eps m ≤ 1/12 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_trans (by linarith [h.large] : 12 ≤ root m) (le_self_pow₀ h.one (by decide))
theorem Big.loss_small (h : Big m) : 11 * loss m ≤ 1 := by
  rw [loss,←mul_div_assoc,mul_one,div_le_iff₀ (pow_pos h.pos _),one_mul]
  exact le_trans (by linarith [h.large] : 11 ≤ root m) (le_self_pow₀ h.one (by decide))
theorem Big.loss_mul (h : Big m) : (m:ℝ) * eps m = loss m := by
  have := h.pos
  rw [eps,loss,←root_eq m]
  field_simp
  ring

theorem Big.d_low (_h : Big m) : (root m)^85 ≤ (d m:ℝ) := Nat.le_ceil _
theorem Big.d_high (h : Big m) : (d m:ℝ) ≤ 2*(root m)^85 := by
  have p : 1 ≤ (root m)^85 := one_le_pow₀ h.one
  exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ (root m)^85)).le.trans (by linarith)

theorem Big.ds (h : Big m) : 1 ≤ d m := by
  exact_mod_cast (one_le_pow₀ h.one).trans h.d_low

theorem Big.k_small (h : Big m) : (d m)^2 ≤ m^16 := by
  have a : (d m:ℝ) ≤ (m:ℝ)^8 := calc
    _ ≤ 2 * root m ^ 85 := h.d_high
    _ ≤ root m * root m ^ 85 := mul_le_mul_of_nonneg_right
      (by linarith [h.large]) (pow_nonneg h.pos.le _)
    _ = root m ^ 86 := by ring
    _ ≤ root m ^ (20*8) := pow_le_pow_right₀ h.one (by decide)
    _ = _ := by rw [pow_mul,root_eq]
  have b : d m ≤ m^8 := by exact_mod_cast a
  simpa only [←pow_mul,show 8*2=16 by decide] using Nat.pow_le_pow_left b 2

theorem Big.D_low (h : Big m) : (m:ℝ)^2 ≤ D m := by
  rw [←root_eq m,←pow_mul,D]
  exact (pow_le_pow_right₀ h.one (by decide : 20*2 ≤ 85)).trans
    (h.d_low.trans (le_self_pow₀ (by exact_mod_cast h.ds) (by decide)))

theorem Big.D_high (h : Big m) : D m ≤ ((m/4).choose 13:ℝ) := by
  have mp := h.1
  have v : (m:ℝ) ≤ 5*((m/4+1-13:ℕ):ℝ) := by
    exact_mod_cast (show m ≤ 5*(m/4+1-13) by omega)
  have f : (0:ℝ) < Nat.factorial 13 := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply le_trans _ (Nat.pow_le_choose _ _)
  rw [le_div_iff₀ f]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 5^13 by positivity)
  rw [←mul_pow]
  apply le_trans _ (pow_le_pow_left₀ h.mp.le v 13)
  have z : (5:ℝ)^13 * 8 * Nat.factorial 13 ≤ root m ^ 5 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) h.2 5)
    norm_num [Nat.factorial]
  have r := pow_le_pow_left₀ (by positivity) h.d_high 3
  unfold D
  rw [←root_eq m]
  linarith only [mul_le_mul_of_nonneg_left r (show 0 ≤ (5:ℝ)^13 * Nat.factorial 13 by positivity),
    mul_le_mul_of_nonneg_right z (pow_nonneg h.pos.le 255)]

theorem Big.huge (hm : Big m) (gap : 13 ≤ k) (tail : k+m/4 ≤ n) :
    D m ≤ (n.choose k:ℝ) := by
  have := hm.1
  apply hm.D_high.trans
  exact_mod_cast (Nat.choose_le_choose 13 (show m/4 ≤ n by omega)).trans
    (Route.choose_middle gap (by omega))

private theorem degreeExp (m : ℕ) :
    (degree ((2^m)^2) (m^16) : ℝ) + 1 ≤ exp (22*m+3) := by
  have hp : (2:ℝ) ≤ exp 1 := by simpa using (show (2:ℝ) ≤ 1+1 by norm_num).trans (add_one_le_exp 1)
  have n : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have hm : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have n2 : ((2:ℝ)^m)^2 + 2 ≤ 4 * ((2:ℝ)^m)^2 := by
    nlinarith
  have k := pow_le_pow_left₀ (by positivity) hm 16
  unfold degree
  push_cast
  calc
    _ ≤ (2^m:ℝ)^2 * ((2^m)^2 * ((4 * (2^m)^2) * (2^m)^16)) + 1 := by
      gcongr
    _ ≤ (2:ℝ) ^ (22*m+3) := by
      rw [pow_add,Nat.mul_comm 22,pow_mul]
      nlinarith only [show (1:ℝ) ≤ ((2:ℝ)^m)^22 from one_le_pow₀ n]
    _ ≤ (exp 1) ^ (22*m+3) := pow_le_pow_left₀ (by norm_num) hp _
    _ = _ := by rw [←exp_nat_mul]; push_cast; ring_nf

theorem Big.prob_small (h : Big m) :
    exp 1 * (2 * exp (-(eps m ^ 2 * (d m:ℝ) / 16))) *
      ((degree ((2^m)^2) (d m ^ 2):ℝ)+1) ≤ 1 := by
  have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have c : degree ((2^m)^2) (d m ^ 2) ≤ degree ((2^m)^2) (m^16) := by
    unfold degree
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.k_small))
  have g : (degree ((2^m)^2) (d m ^ 2):ℝ)+1 ≤ exp (22*m+3) :=
    (add_le_add_right (Nat.cast_le.mpr c) 1).trans (degreeExp m)
  have b : 32*(m:ℝ) ≤ eps m ^ 2 * (d m:ℝ) / 16 := by
    have := h.pos
    rw [eps,←root_eq m,div_pow,one_pow,one_div,inv_mul_eq_div,div_div,le_div_iff₀ (by positivity)]
    linarith only [h.d_low,mul_le_mul_of_nonneg_right h.large (pow_nonneg h.pos.le 84)]
  have z : (1:ℝ) ≤ m := by have := h.1; exact_mod_cast (show 1 ≤ m by omega)
  calc
    _ ≤ exp 1 * (exp 1 * exp (-(eps m ^ 2 * (d m:ℝ) / 16))) * exp (22*m+3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
        (exp_pos _).le) (exp_pos _).le) g (by positivity) (by positivity)
    _ ≤ 1 := by rw [←exp_add,←exp_add,←exp_add,exp_le_one_iff]; linarith

def config (m : ℕ) (hm : Big m) : Scale where
  n := (2^m)^2
  k := (d m)^2
  d := d m
  D := D m
  ε := eps m
  hn := by positivity
  hk := pow_pos hm.ds _
  hd := by exact_mod_cast hm.ds
  hD := by unfold D;push_cast;ring
  hk' := by push_cast;rfl
  he := hm.eps_pos
  he' := hm.eps_small
  small := hm.prob_small

end
end Step13
