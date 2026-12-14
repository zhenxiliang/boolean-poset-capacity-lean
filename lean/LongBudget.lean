import LongLimit

/-!
# Sublinear budgets for alternative skeletons

For any fixed number t of discarded bits, a maximum standard packing in
the remaining cube eventually contains every touched row. First obtaining
the estimate for every fixed t lets the error tend to zero without any
rounding conventions for a slowly varying t.
-/
namespace LongChains
open BooleanExtensions Blocks Real SymmetricChains Filter
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {N n t k M m : ℕ}

def forbidden (N k : ℕ) := maxRows (N+1) k + 1

theorem shorter_max (hn : 0 < n) (hk : 0 < k) (le : n ≤ N) :
    standardMax n k ≤ forbidden N k := by
  have h := (standard_spec hn k).admits
  have code : Admits (Original k (standardMax n k)) (N+1) := by
    by_contra no
    have lt := dim_gt_of_no_code no
    have p := dim_le h
    omega
  exact (le_maxRows hk code).trans (Nat.le_succ _)

theorem prefix_room (hn : 0 < n) (hk : 2 ≤ k) (dim : N = n+t)
    (tiny : (k:ℝ)/√(n:ℝ) ≤ 1/68) :
    forbidden N k ≤ 2^(t+3)*standardMax n k := by
  have sn := slack_tiny hk tiny hn
  have small : k^2 ≤ n := by
    have q : (k:ℝ) ≤ √(n:ℝ) := by
      linarith only [(div_le_iff₀ (by positivity)).mp tiny,sqrt_nonneg (n:ℝ)]
    exact_mod_cast (le_sqrt (by positivity) (by positivity)).mp q
  have n4 : 4 ≤ 2^n := by
    exact (show 2^2 ≤ 2^n from Nat.pow_le_pow_right (by decide) (by nlinarith))
  have b : 2^n ≤ 4*(k*standardMax n k) := by omega
  have fit : k+2 ≤ N := by nlinarith
  have c := (maximum_bounds hk fit).2
  have ka : k ≤ 2^N := by have := Nat.lt_two_pow_self (n:=N); omega
  have upper : k*forbidden N k ≤ 2*2^N := by
    rw [forbidden,Nat.mul_succ]
    omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k)
  apply upper.trans
  calc
    _ = (2*2^t)*2^n := by rw [dim,pow_add]; ring
    _ ≤ (2*2^t)*(4*(k*standardMax n k)) := Nat.mul_le_mul_left _ b
    _ = _ := by rw [pow_add]; ring

theorem shrink (h : N ≤ 2*n) : √((N:ℝ)+1) ≤ 2*√((n:ℝ)+1) := by
  have l : (N:ℝ) ≤ 2*n := by exact_mod_cast h
  rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity)]
  linarith

def weighted (N k : ℕ) (x : ℝ) :=
  (1 - x/2^(N+1)) * √((N:ℝ)+1) / ((k-1:ℕ):ℝ)

theorem weighted_mono (N k : ℕ) : Antitone (weighted N k) := by
  intro x y le
  unfold weighted
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact sub_le_sub_left (div_le_div_of_nonneg_right le (by positivity)) _

theorem constant_error (hk : 2 ≤ k) (dim : N = n+t) (near : N ≤ 2*n)
    (small : k^2 ≤ n) :
    (2^(n+1) - 2*(k:ℝ)*standardMax n k - 4) / 2^(N+1) *
      √((N:ℝ)+1) / ((k-1:ℕ):ℝ) ≤ 34/2^t := by
  let x := 2^(n+1) - 2*(k:ℝ)*standardMax n k - 4
  let d : ℝ := ((k-1:ℕ):ℝ)
  have pd : 0 < d := by unfold d; exact_mod_cast (show 0 < k-1 by omega)
  have pn : 0 < n := by nlinarith
  have vol := volume (standard_spec pn k).admits
  have nonneg : 0 ≤ x := by
    have b : 2*(k:ℝ)*standardMax n k + 4 ≤ 2^(n+1) := by exact_mod_cast vol
    unfold x
    linarith
  have e : scaledSlack n k (standardMax n k) =
      x/2^(n+1) * √((n:ℝ)+1) / d := by
    unfold x d scaledSlack slack
    rw [sub_div,sub_div,div_self (by positivity),add_div]
    ring
  have upper := scaled_cap hk small
  rw [e] at upper
  change x/2^(N+1) * √((N:ℝ)+1) / d ≤ _
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (shrink near) (by positivity)) pd.le)
  rw [show N+1=n+1+t by omega,pow_add (2:ℝ) (n+1) t]
  calc
    _ = 2*(x/2^(n+1) * √((n:ℝ)+1) / d)/2^t := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

variable {I : Type} [Fintype I] {A : Set (Original k M)} (idx : A → I)

theorem weighted_bounds (hk : 2 ≤ k) (dim : N = n+t) (near : N ≤ 2*n)
    (small : k^2 ≤ n) (limit : (skeleton A).card ≤ standardMax n k)
    (room : standardMax n k ≤ M) :
    scaledSlack N k M - 34/2^t ≤ weighted N k (Lambda idx) ∧
    weighted N k (Lambda idx) ≤ scaledSlack N k M := by
  obtain ⟨lo,hi⟩ := alternate_skeleton idx (show 0 < n by nlinarith) limit room
  have a := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hi (show (0:ℝ) ≤ 2^(N+1) by positivity))
    (sqrt_nonneg ((N:ℝ)+1))
  have b := div_le_div_of_nonneg_right a (show 0 ≤ ((k-1:ℕ):ℝ) by positivity)
  have c := b.trans (constant_error hk dim near small)
  refine ⟨?_,weighted_mono _ _ (sub_nonneg.mp lo)⟩
  rw [sub_le_comm]
  apply le_trans _ c
  unfold weighted scaledSlack slack
  exact le_of_eq (by ring)

#print axioms weighted_bounds
end
end LongChains
