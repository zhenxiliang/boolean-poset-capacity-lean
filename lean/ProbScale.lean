import ProbTail

/-! Parameters and dependency degree for the four rounds. -/
namespace TestRounding
open Finset Real
open scoped Classical
noncomputable section

def degree (n k : ℕ) := n * (n * ((n+2) * k))

/-- The sparsity parameter n bounds both the size of an edge block and the
number of edges relevant to a single test. -/
structure Scale where
  n : ℕ
  k : ℕ
  d : ℝ
  D : ℝ
  ε : ℝ
  hn : 0 < n
  hk : 0 < k
  hd : 1 ≤ d
  hD : D = d * k
  hk' : (k:ℝ) = d^2
  he : 0 < ε
  he' : ε ≤ 1/12
  small : exp 1 * (2 * exp (-(ε^2 * d / 16))) * ((degree n k:ℝ)+1) ≤ 1

namespace Scale
variable (p : Scale)
theorem dp : 0 < p.d := lt_of_lt_of_le zero_lt_one p.hd
theorem kp : 0 < (p.k:ℝ) := Nat.cast_pos.mpr p.hk
theorem dD : p.d ≤ p.D := by
  rw [p.hD]
  exact le_mul_of_one_le_right p.dp.le (by exact_mod_cast p.hk)
theorem Dp : 0 < p.D := p.dp.trans_le p.dD
theorem D1 : 1 ≤ p.D := p.hd.trans p.dD
theorem e1 : p.ε ≤ 1 := p.he'.trans (by norm_num)
theorem div : p.D / p.k = p.d := by rw [p.hD,mul_div_cancel_right₀ _ p.kp.ne']
theorem inv : p.d / p.k = 1 / p.d := by rw [p.hk']; have := p.dp; field_simp;ring
theorem degpos : 0 < degree p.n p.k := by
  have := p.hn
  have := p.hk
  unfold degree
  positivity
end Scale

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

private theorem probSmall (m : ℕ) (hm : 8 ≤ m) :
    exp 1 * (2 * exp (-((1 / (m:ℝ)^2)^2 * (m:ℝ)^8 / 16))) *
      ((degree ((2^m)^2) (m^16):ℝ)+1) ≤ 1 := by
  have h : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have eq : (1 / (m:ℝ)^2)^2 * (m:ℝ)^8 / 16 = (m:ℝ)^4 / 16 := by field_simp; ring
  have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  rw [eq]
  calc
    _ ≤ exp 1 * (exp 1 * exp (-((m:ℝ)^4/16))) * exp (22*m+3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
        (exp_pos _).le) (exp_pos _).le) (degreeExp m) (by positivity) (by positivity)
    _ ≤ 1 := by
      rw [←exp_add, ←exp_add, ←exp_add, ←exp_zero, exp_le_exp]
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 3) hp.le
      simp only [exp_zero]; linarith

/-- Explicit threshold for the probabilistic estimates alone. -/
def scale (m : ℕ) (hm : 8 ≤ m) : Scale where
  n := (2^m)^2
  k := m^16
  d := (m:ℝ)^8
  D := (m:ℝ)^24
  ε := 1 / (m:ℝ)^2
  hn := by positivity
  hk := by have : 0 < m := by omega
           positivity
  hd := one_le_pow₀ (by exact_mod_cast (show 1 ≤ m by omega))
  hD := by push_cast; ring
  hk' := by push_cast; ring
  he := by have : 0 < m := by omega
           positivity
  he' := by
    have h : (8:ℝ) ≤ m := by exact_mod_cast hm
    have : 0 < (m:ℝ) := by linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  small := probSmall m hm

end
end TestRounding
