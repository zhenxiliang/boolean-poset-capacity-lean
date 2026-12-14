import LongSkeleton

/-! Finite, uniform error for the maximum, the first forbidden copy
and the maximum subject to the four prescribed skeleton labels. -/
namespace LongChains
open BooleanExtensions SymmetricChains Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {k N M : ℕ}

theorem rect_bound (N : ℕ) : N*rectWidth N ≤ 2*2^N := by
  let a := N-N/2
  let b := N/2
  have sum : a+b = N := by unfold a b; omega
  have one : N ≤ 2*(a+1) := by unfold a; omega
  have two : N ≤ 2*(b+1) := by unfold b; omega
  have bound : (N*rectWidth N)^2 ≤ (2*2^N)^2 := by
    calc
      _ = (N*N)*(width a*width b)^2 := by change (N*(width a * width b))^2 = _; ring
      _ ≤ (2*(a+1)*(2*(b+1)))*(width a*width b)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul one two)
      _ = 4*(width a^2*(a+1))*(width b^2*(b+1)) := by ring
      _ ≤ 4*(2^a)^2*(2^b)^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (middle_sq a)) (middle_sq b)
      _ = _ := by rw [←sum,pow_add]; ring
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp bound

theorem width_bound (small : k^2 ≤ N) : k*width N ≤ 2^N := by
  have b : (k*width N)^2 ≤ (2^N)^2 := by
    rw [mul_pow,mul_comm]
    exact (Nat.mul_le_mul_left _ (show k^2 ≤ N+1 by omega)).trans (middle_sq N)
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp b

theorem excess_upper (hn : 0 < N) (hk : 2 ≤ k) (lo : standardMax N k ≤ M) :
    N*2^N ≤ N*(k*M+2) + N*((k-1)*width N) + 4*k^2*2^N := by
  have a := standard_lower hn (show 0 < k by omega)
  have b := Nat.mul_le_mul_left N a
  have c := Nat.mul_le_mul_left (k^2) (rect_bound N)
  have d := Nat.mul_le_mul_left (N*rectWidth N) (Nat.pow_le_pow_left (Nat.sub_le k 1) 2)
  have e := Nat.mul_le_mul_left (N*k) lo
  have f := Nat.mul_le_mul_left (2*k) (Nat.lt_two_pow_self (n:=N)).le
  have g := Nat.mul_le_mul_right (2^N) (show k ≤ k^2 by nlinarith)
  nlinarith only [b,c,d,e,f,g,Nat.zero_le N]

theorem excess_lower (hn : k+2 ≤ N) (hk : 2 ≤ k) (small : k^2 ≤ N)
    (hi : M ≤ maxRows (N+1) k + 1) :
    N*(k*M+2) + N*((k-1)*width N) ≤ N*2^N + 4*k^2*2^N := by
  let d := k-1
  have upper : k*M + middle N d + 2 ≤ 2^N + k := by
    have b := (maximum_bounds hk hn).2
    have c := Nat.mul_le_mul_left k hi
    rw [Nat.mul_succ] at c
    unfold d
    omega
  have s := central_estimate (N:=N) (show d ≤ N+1 by unfold d; omega)
  have t : d^3 * width N ≤ k^2 * 2^N := by
    rw [pow_succ,mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le k 1) 2)
      ((Nat.mul_le_mul_right _ (Nat.sub_le k 1)).trans (width_bound small))
  have x := Nat.mul_le_mul (Nat.lt_two_pow_self (n:=N)).le (show k ≤ k^2 by nlinarith)
  have y := Nat.mul_le_mul_left N upper
  change N*(k*M+2) + N*(d*width N) ≤ _
  nlinarith only [s,t,x,y,Nat.zero_le (k^2 * 2^N)]

def slack (N k M : ℕ) := 1 - (2*(k:ℝ)*M+4)/2^(N+1)
def scaledSlack (N k M : ℕ) := slack N k M * √((N:ℝ)+1) / ((k-1:ℕ):ℝ)

theorem slack_formula (N k M : ℕ) :
    slack N k M = 1 - Blocks.Lambda (index 0 k M 0 false) / (2:ℝ)^(N+1) := by
  rw [slack,original_lambda]

theorem next_slack (N k M : ℕ) :
    slack N k (M+1) = slack N k M - k/(2:ℝ)^N := by
  rw [slack,slack,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem slack_error (hk : 2 ≤ k) (small : k^2 ≤ N) (lo : standardMax N k ≤ M)
    (hi : M ≤ maxRows (N+1) k + 1) :
    |slack N k M - ((k-1:ℕ):ℝ)*ratio N| ≤ 4*(k:ℝ)^2/N := by
  have hn : k+2 ≤ N := by nlinarith
  have pn : 0 < N := by omega
  have l : (N:ℝ)*(k*(M:ℝ)+2) + N*(((k-1:ℕ):ℝ)*width N) ≤ N*2^N + 4*(k:ℝ)^2*2^N := by
    exact_mod_cast excess_lower hn hk small hi
  have u : (N:ℝ)*2^N ≤ N*(k*(M:ℝ)+2) + N*(((k-1:ℕ):ℝ)*width N) + 4*(k:ℝ)^2*2^N := by
    exact_mod_cast excess_upper pn hk lo
  have e : slack N k M - ((k-1:ℕ):ℝ)*ratio N =
      ((2:ℝ)^N - (k*(M:ℝ)+2) - ((k-1:ℕ):ℝ)*width N)/2^N := by
    rw [slack,ratio,pow_succ]
    field_simp
    ring
  have ab (x : ℝ) : |x| * (N:ℝ) = |x * N| := by
    rw [abs_mul,abs_of_pos (show (0:ℝ) < N by positivity)]
  rw [e,abs_div,abs_of_pos (show (0:ℝ) < 2^N by positivity),
    div_le_div_iff₀ (by positivity) (by positivity),ab,abs_le]
  constructor <;> linarith only [l,u]

theorem scaled_error (hk : 2 ≤ k) (small : k^2 ≤ N) (lo : standardMax N k ≤ M)
    (hi : M ≤ maxRows (N+1) k + 1) :
    |scaledSlack N k M - scaled N| ≤ 16*((k:ℝ)/√(N:ℝ)) := by
  let d : ℝ := ((k-1:ℕ):ℝ)
  have pn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by nlinarith)
  have pos : 0 < (N:ℝ) := by linarith
  have pd : 0 < d := by unfold d; exact_mod_cast (show 0 < k-1 by omega)
  have kd : (k:ℝ) ≤ 2*d := by unfold d; exact_mod_cast (show k ≤ 2*(k-1) by omega)
  have rt : √((N:ℝ)+1) ≤ 2*√(N:ℝ) := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity)]
    linarith
  have t : scaledSlack N k M - scaled N =
      (slack N k M - d * ratio N) * (√((N:ℝ)+1) / d) := by
    change slack N k M * √((N:ℝ)+1) / d - √((N:ℝ)+1)*ratio N = _
    field_simp
    ring
  rw [t,abs_mul,abs_of_pos (show (0:ℝ) < √((N:ℝ)+1)/d by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right (slack_error hk small lo hi) (by positivity))
  have q : k * √((N:ℝ)+1) ≤ 2*d*(2*√(N:ℝ)) := mul_le_mul kd rt (by positivity) (by positivity)
  rw [div_mul_div_comm,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ (k:ℝ) * √(N:ℝ) by positivity),
    congrArg (fun x => (k:ℝ)*d*x) (sq_sqrt pos.le)]

#print axioms slack_error
#print axioms scaled_error
end
end LongChains
