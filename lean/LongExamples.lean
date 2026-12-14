import LongBand
import LongLP
import TenLoss

/-!
# Explicit nonsolvable examples at fixed dimension and fixed capacity
GPT、甄喜亮、胡涵

All displayed objects here are actual finite posets with their own
decompositions. The prefix length r can exceed the suffix length.
-/
namespace LongChains
open Finset Blocks BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {a k M r b s h m N : ℕ}

def half (m h : ℕ) := min (h/2) (m/8)
def copies (N k : ℕ) := tails N (k-1) / k + 1

theorem half_spec (hm : 16 ≤ m) (hh : 4 ≤ h) :
    2 ≤ half m h ∧ 2 * half m h ≤ h ∧ 8 * half m h ≤ m := by
  unfold half
  omega

theorem half_comp (hm : 16 ≤ m) (hh : 4 ≤ h) :
    min h m ≤ 16 * half m h := by
  unfold half
  omega

theorem copies_bounds (hk : 0 < k) :
    tails N (k-1) < k * copies N k ∧ k * copies N k ≤ tails N (k-1)+k := by
  have := Nat.mod_lt (tails N (k-1)) hk
  have := Nat.div_add_mod (tails N (k-1)) k
  rw [copies,Nat.mul_succ]
  omega

theorem just_over (hr : 2 ≤ r) (hk : 0 < k) (fit : k-1 ≤ m+2) :
    r+m < dim (P (r-2) k (copies (m+1) k) 0) := by
  apply dim_gt_of_no_code
  rw [show r+m = (r-2)+((m+1)+1) by omega]
  apply rank_impossible _ _ hk (ranks_le (N:=m+1) fit)
  have c := (copies_bounds (N:=m+1) hk).1
  unfold tails middle at c
  omega

theorem ratio_exact (hr : 2 ≤ r) (m k M : ℕ) :
    Lambda (index (r-2) k M 0 true) / (2:ℝ)^(r+m) =
      ((k:ℝ)*M + 2) / 2^(m+1) := by
  rw [lambda_exact,show r+m=(r-2)+((m+1)+1) by omega,pow_add,pow_succ (2:ℝ) (m+1)]
  push_cast
  field_simp
  ring

theorem ratio_upper (hr : 2 ≤ r) (hk : 0 < k) (fit : k-1 ≤ m+2) :
    Lambda (index (r-2) k (copies (m+1) k) 0 true) / (2:ℝ)^(r+m) ≤
      1 - (middle (m+1) (k-1) : ℝ) / 2^(m+1) + ((k:ℝ)+2) / 2^(m+1) := by
  rw [ratio_exact hr]
  have n : k * copies (m+1) k + middle (m+1) (k-1) ≤ 2^(m+1) + k := by
    have u := (copies_bounds (N:=m+1) hk).2
    have v := middle_le (N:=m+1) fit
    unfold tails at u
    omega
  have q : (k:ℝ) * copies (m+1) k + middle (m+1) (k-1) ≤ 2^(m+1) + k := by
    exact_mod_cast n
  field_simp
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

abbrev Target (r m h : ℕ) := P (r-2) (half m h) (copies (m+1) (half m h)) 0
abbrev targetIdx (r m h : ℕ) := index (r-2) (half m h) (copies (m+1) (half m h)) 0 true

/-- The example in §4.2 with the explicit floor in the number of copies. -/
theorem target_example (hr : 2 ≤ r) (hm : 16 ≤ m) (hh : 4 ≤ h) :
    Decomposition (targetIdx r m h) h ∧ rStar (targetIdx r m h) = r ∧
    r+m < dim (Target r m h) ∧
    Lambda (targetIdx r m h) / (2:ℝ)^(r+m) ≤
      1 - (middle (m+1) (half m h-1) : ℝ) / 2^(m+1) + ((half m h:ℝ)+2) / 2^(m+1) := by
  obtain ⟨lo,hi,small⟩ := half_spec hm hh
  exact ⟨components _ _ _ _ hi (by omega),
    (star_exact _ _ _ _).trans (Nat.sub_add_cancel hr),
    just_over hr (by omega) (by omega),ratio_upper hr (by omega) (by omega)⟩

def satRows (b k : ℕ) := (2^(b+1)-2)/k
def dots (b k : ℕ) := 2^(b+2)-2*k*satRows b k-4
abbrev Full (r b k : ℕ) := P (r-2) k (satRows b k) (dots b k)
abbrev fullIdx (r b k : ℕ) := index (r-2) k (satRows b k) (dots b k) true

theorem filled (b k : ℕ) : 2*k*satRows b k + 4 + dots b k = 2^(b+2) := by
  have p : 2 ≤ 2^(b+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n:=b); omega
  have j : k*satRows b k ≤ 2^(b+1)-2 := Nat.mul_div_le _ _
  unfold dots
  rw [pow_succ 2 (b+1),mul_assoc]
  omega

theorem full_capacity (hr : 2 ≤ r) (b k : ℕ) :
    Lambda (fullIdx r b k) = (2:ℝ)^(r+b) := by
  have t : 2*(k:ℝ)*satRows b k + 4 + dots b k = (2:ℝ)^(b+2) := by
    exact_mod_cast filled b k
  rw [lambda_exact,t,←pow_add,show r-2+(b+2)=r+b by omega]

theorem full_mem (hr : 2 ≤ r) (hh : 1 ≤ h) (fit : 2*k ≤ h) (b : ℕ) (full : Bool) :
    dim (Full r b k) - (r+b) ∈ Losses full r b h :=
  full_loss (components _ _ _ _ fit hh)
    ((star_exact _ _ _ _).trans (Nat.sub_add_cancel hr)) (full_capacity hr b k) full

theorem full_base (hr : 2 ≤ r) (hk : 2 ≤ k) (room : k+1 ≤ b) :
    r+b < dim (Full r b k) := by
  apply dim_gt_of_no_code
  rw [show r+b = (r-2)+((b+1)+1) by omega]
  intro h
  obtain ⟨f⟩ := family_of_admits h
  exact (RankCut.Family.saturated_base hk room).false f

theorem full_rank_bound (hr : 2 ≤ r) (hk : 0 < k) (hs : N = b+s+1)
    (fit : k-1 ≤ N+1) (few : tails N (k-1) < k*satRows b k) :
    r+b+s < dim (Full r b k) := by
  apply dim_gt_of_no_code
  rw [show r+b+s = (r-2)+(N+1) by omega]
  apply rank_impossible _ _ hk (ranks_le fit)
  unfold tails middle at few
  omega

#print axioms target_example
#print axioms full_base
#print axioms full_capacity
#print axioms full_mem
end
end LongChains
