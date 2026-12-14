import LongMiddle
import LongGap

/-! Quantitative estimates after the loss from rounding the number of rows. -/
namespace LongChains
open Finset Real Blocks
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
variable {N k : ℕ} {x : ℝ}

theorem pow_room (hn : 16 ≤ N) : 256*N ≤ 2^N := by
  induction N, hn using Nat.le_induction with
  | base => decide +kernel
  | succ N _ ih => rw [pow_succ]; omega

theorem short_count (hn : 256 ≤ N) (hk : 2 ≤ k) (small : k^2 ≤ 64*N) :
    k*2^N + 128*N.sqrt*(k+2) ≤ 128*N.sqrt*middle N (k-1) := by
  have q := middle_mass hn (show 0 < k-1 by omega)
    ((Nat.pow_le_pow_left (Nat.sub_le k 1) 2).trans small)
  have a : k * 2^N ≤ 64 * N.sqrt * middle N (k-1) := by
    have b := Nat.mul_le_mul_right (2^N) (show k ≤ 2*(k-1) by omega)
    nlinarith
  have b : 128*N.sqrt*(k+2) ≤ k*2^N := by
    have p := pow_room (show 16 ≤ N by omega)
    have l : N.sqrt ≤ N := Nat.sqrt_le_self _
    calc
      _ ≤ 128*N.sqrt*(2*k) := Nat.mul_le_mul_left _ (by omega)
      _ = k*(256*N.sqrt) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem short_fraction (hn : 256 ≤ N) (hk : 2 ≤ k) (small : k^2 ≤ 64*N)
    (cap : x ≤ 1 - (middle N (k-1) : ℝ)/2^N + ((k:ℝ)+2)/2^N) :
    (k:ℝ) ≤ 128 * √(N:ℝ) * (1-x) := by
  have p : 0 < N.sqrt := Nat.sqrt_pos.mpr (by omega)
  have q : (k:ℝ)*2^N + 128*(N.sqrt:ℝ)*(k+2) ≤ 128*(N.sqrt:ℝ)*middle N (k-1) := by
    exact_mod_cast short_count hn hk small
  have b : (k:ℝ) ≤ 128*(N.sqrt:ℝ)*(1-x) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^N by positivity)
    have up : x * 2^N ≤ (2:ℝ)^N - middle N (k-1) + (k+2) := by
      have t := mul_le_mul_of_nonneg_right cap (show (0:ℝ) ≤ 2^N by positivity)
      rw [add_mul,sub_mul,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity),
        one_mul] at t
      exact t
    nlinarith only [q,mul_le_mul_of_nonneg_left up (show (0:ℝ) ≤ (N.sqrt:ℝ) by positivity)]
  have rt : (N.sqrt:ℝ) ≤ √(N:ℝ) :=
    (le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' N)
  have nn : 0 ≤ 1-x := by
    by_contra! lt
    have z : 128*(N.sqrt:ℝ)*(1-x) < 0 := mul_neg_of_pos_of_neg (by positivity) lt
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  exact b.trans (mul_le_mul_of_nonneg_right (by gcongr) nn)

theorem round_room (hn : 16 ≤ N) : ((N:ℝ)+2) * (3/2:ℝ)^N ≤ (2:ℝ)^N := by
  induction N, hn using Nat.le_induction with
  | base => norm_num
  | succ N hn ih =>
    have l : (16:ℝ) ≤ N := by exact_mod_cast hn
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have v := mul_le_mul_of_nonneg_right (show ((N:ℝ)+1+2)*(3/2) ≤ ((N:ℝ)+2)*2 by linarith)
      (show (0:ℝ) ≤ (3/2)^N by positivity)
    nlinarith only [ih,v]

theorem rounding_tail (hn : 16 ≤ N) (hk : k ≤ N) :
    ((k:ℝ)+2)/2^N ≤ exp (-((k:ℝ)^2/(8*N))) := by
  have pn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1 : (k:ℝ)^2/(8*N) ≤ (N:ℝ)*(1/8) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show (k:ℝ) ≤ N by exact_mod_cast hk]
  have h2 : exp (1/8) ≤ (3/2:ℝ) := by
    have b := add_one_le_exp (-(1/8))
    rw [exp_neg,←one_div,le_div_iff₀ (exp_pos _)] at b
    linarith
  have up : exp ((k:ℝ)^2/(8*N)) ≤ (3/2:ℝ)^N := by
    apply le_trans (exp_le_exp.mpr h1)
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le h2 _
  rw [exp_neg,←one_div,div_le_div_iff₀ (by positivity) (exp_pos _),one_mul]
  exact (mul_le_mul (by exact_mod_cast Nat.add_le_add_right hk 2) up
    (exp_pos _).le (by positivity)).trans (round_room hn)

theorem long_fraction (hn : 256 ≤ N) (hk : 2 ≤ k) (fit : k ≤ N)
    (cap : x ≤ 1 - (middle N (k-1) : ℝ)/2^N + ((k:ℝ)+2)/2^N) :
    x ≤ 3 * exp (-((k:ℝ)^2/(8*N))) := by
  have pn : 0 < N := by omega
  have fit' : k-1 ≤ N+1 := by omega
  have small : (k:ℝ)^2/(8*N) ≤ ((k-1:ℕ):ℝ)^2/(2*N) := by
    have sq := Nat.pow_le_pow_left (show k ≤ 2*(k-1) by omega) 2
    have z : (k:ℝ)^2 ≤ (2*((k-1:ℕ):ℝ))^2 := by exact_mod_cast sq
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℝ) N)]
  have tails_eq : 1 - (middle N (k-1) : ℝ)/2^N = (tails N (k-1):ℝ)/2^N := by
    rw [tails,Nat.cast_sub (middle_le fit'),Nat.cast_pow,Nat.cast_ofNat,sub_div,
      div_self (by positivity)]
  rw [tails_eq] at cap
  have u : (tails N (k-1) : ℝ)/2^N ≤ 2 * exp (-((k:ℝ)^2/(8*N))) := by
    rw [div_le_iff₀ (by positivity),mul_comm _ ((2:ℝ)^N)]
    exact (tail_bound pn fit').trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg small)) (by norm_num))
      (by positivity))
  linarith only [cap,u,rounding_tail (by omega) fit]

theorem long_gaps (hn : 256 ≤ N) (hk : 2 ≤ k) (fit : k ≤ N)
    (large : 64*N ≤ k^2) (hx : 0 < x)
    (cap : x ≤ 1 - (middle N (k-1) : ℝ)/2^N + ((k:ℝ)+2)/2^N) :
    1/2 ≤ 1-x ∧ (k:ℝ)^2 ≤ 16*N*(-log x/log 2) := by
  have p : 0 < N := by omega
  let q := (k:ℝ)^2/(16*N)
  have lo : 4 ≤ q := by
    unfold q
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show 4*(16*N) ≤ k^2 by omega)
  have e : 5 ≤ exp q := by linarith [add_one_le_exp q]
  have upper : x ≤ exp (-q) := by
    apply le_trans (long_fraction hn hk fit cap)
    rw [show -((k:ℝ)^2/(8*N)) = -q + -q by unfold q; ring,exp_add,←mul_assoc]
    have u : 3*exp (-q) ≤ 1 := by
      rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      linarith
    exact (mul_le_mul_of_nonneg_right u (exp_pos _).le).trans (by rw [one_mul])
  constructor
  · rw [exp_neg,←one_div] at upper
    have v : 1/exp q ≤ (1/2:ℝ) := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  · have lg := log_le_log hx upper
    rw [log_exp] at lg
    have l2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have t : q ≤ -log x/log 2 := by
      rw [le_div_iff₀ (log_pos (by norm_num))]
      nlinarith
    unfold q at t
    rw [div_le_iff₀ (by positivity),mul_comm _ (16*(N:ℝ))] at t
    exact t

#print axioms short_fraction
#print axioms long_gaps
end
end LongChains
