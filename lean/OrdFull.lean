import OrdCompress
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Exact dimension at full binomial capacity

The interior binomial coefficients exceed m and their 2-parts do not.
For m+1 a power of two we use a congruence modulo 8 to prove that
the third level resets the extra bit.
-/
namespace OrdRanks
open Finset BooleanExtensions
variable {m k j d t : ℕ}

theorem rising (p : j ≤ k) (u : k ≤ m / 2) : m.choose j ≤ m.choose k := by
  induction k,p using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left u)

theorem interior_large (l : 2 ≤ j) (u : j+2 ≤ m) : m < m.choose j := by
  have b : m < m.choose 2 := by
    rw [Nat.choose_two_right]
    have p := Nat.mul_le_mul_left m (show 3 ≤ m-1 by omega)
    omega
  apply b.trans_le
  by_cases s : j ≤ m/2
  · exact rising l s
  rw [← Nat.choose_symm (show j ≤ m by omega)]
  exact rising (by omega) (by omega)

theorem interior_neq (l : 2 ≤ j) (u : j+2 ≤ m) (d : ℕ) : m.choose j ≠ 2^d := by
  intro e
  have b := Nat.pow_factorization_choose_le (p := 2) (k := j) (show 0 < m by omega)
  rw [e,Nat.prime_two.factorization_pow,Finsupp.single_eq_same] at b
  exact not_le_of_gt (interior_large l u) (e.le.trans b)

theorem mersenne_reset (p : 4 ≤ m) (e : m+1 = 2^d) :
    m.choose 2 + 2 ≤ 2^bits (m.choose 2) := by
  have hd : 3 ≤ d := by
    by_contra! b
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ 2 by omega)
    omega
  have md : 8 ∣ m+1 := e.symm ▸ (show 2^3 ∣ 2^d from pow_dvd_pow 2 hd)
  have mod : m * (m-1) % 8 = 2 := by
    rw [Nat.mul_mod,show m%8=7 by omega,show (m-1)%8=6 by omega]
  have big := interior_large (m := m) (j := 2) le_rfl p
  have b : m.choose 2 ≤ 2^bits (m.choose 2) := Nat.le_pow_clog (by decide) _
  have j : 2 ≤ bits (m.choose 2) := bits_gt.mpr (by omega)
  have div : 4 ∣ 2^bits (m.choose 2) := pow_dvd_pow 2 j
  have odd : m.choose 2 % 4 = 1 := by rw [Nat.choose_two_right]; omega
  omega

theorem step_idle {a : ℕ} (neq : a ≠ 2^bits a) :
    step (t,t) a = (t+bits a,t+bits a) := by
  have b : a ≤ 2^bits a := Nat.le_pow_clog (by decide) _
  have l : bits a ≤ bits (a+2) := Nat.clog_mono_right _ (by omega)
  rw [step,bits_flat (show a ≤ a+1 by omega) (by omega)]
  congr 1 <;> omega

def B (m k : ℕ) := ∑ i ∈ range k, bits (m.choose i)
def bonus (m : ℕ) := if m = 2^bits m then 1 else 0
theorem B_next (m k : ℕ) : B m (k+1) = B m k + bits (m.choose k) :=
  sum_range_succ _ k

theorem run_first (m : ℕ) : run (Nat.choose m) 1 = (0,1) := by
  simp [run,step]

theorem run_three (p : 4 ≤ m) : run (Nat.choose m) 3 =
    (B m 3 + bonus m,B m 3 + bonus m) := by
  have v := interior_neq (m := m) (j := 2) le_rfl p (bits (m.choose 2))
  have bm : B m 3 = bits m + bits (m.choose 2) := by
    rw [B_next,B_next,B_next]
    simp [B]
  rw [run,run,run_first,Nat.choose_one_right,bm]
  by_cases eq : m = 2^bits m
  · have po : 0 < bits m := Nat.clog_pos (by decide) (by omega)
    have fst : step (0,1) m = (bits m+1,bits m+1) := by
      conv_lhs => rhs; rw [eq]
      simpa using step_power (t := 0) (e := 1) (by decide) po
    rw [fst,step_idle v,bonus,if_pos eq]
    congr 1 <;> omega
  rw [bonus,if_neg eq,add_zero]
  by_cases al : m+1 = 2^bits m
  · rw [step_almost (t := 0) (e := 1) (by decide) al,
      step_inside (e := 1) (by decide) (mersenne_reset p al)]
    simp
  have b : m ≤ 2^bits m := Nat.le_pow_clog (by decide) _
  rw [step_inside (t := 0) (e := 1) (a := m) (by decide) (by omega),step_idle v]
  simp

theorem run_inside (l : 3 ≤ k) (r : k+1 ≤ m) : run (Nat.choose m) k =
    (B m k + bonus m,B m k + bonus m) := by
  induction k,l using Nat.le_induction with
  | base => exact run_three r
  | succ k l ih =>
    rw [run,ih (by omega),step_idle (interior_neq (by omega : 2 ≤ k) r _),B_next]
    congr 1 <;> omega

theorem run_full (p : 4 ≤ m) :
    (run (Nat.choose m) (m+1)).1 = B m (m+1) + 2 * bonus m := by
  have prev := run_inside (k := m-1) (m := m) (by omega) (by omega)
  have e : m.choose (m-1) = m := by
    rw [Nat.choose_symm (show 1 ≤ m by omega),Nat.choose_one_right]
  have a : run (Nat.choose m) m = step (B m (m-1)+bonus m,B m (m-1)+bonus m) m := by
    conv_lhs => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ m by omega)]
    rw [run,prev,e]
  have b : B m m = B m (m-1) + bits m := by
    conv_lhs => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ m by omega)]
    rw [B_next,e]
  rw [run,a,Nat.choose_self,B_next,b,Nat.choose_self,bits_one]
  by_cases eq : m = 2^bits m
  · have po : 0 < bits m := Nat.clog_pos (by decide) (by omega)
    have f (n : ℕ) : step (n,n) m = (n+bits m,n+bits m+1) := by
      conv_lhs => rhs; rw [eq]
      exact step_power (e := 0) (by decide) po
    rw [f,step_unit (e := 1) (by decide),bonus,if_pos eq]
    dsimp
    omega
  rw [step_idle eq,bonus,if_neg eq]
  simp [step]

theorem power_iff : (∃ d : ℕ, m = 2^d) ↔ m = 2^bits m := by
  constructor
  · rintro ⟨d,rfl⟩; rw [bits_pow]
  exact fun h => ⟨_,h⟩

/-- Formula (6). -/
theorem full_formula (m : ℕ) :
    D (bin m) = (∑ i, bits (bin m i)) +
      (if m = 0 then 0 else if m ≤ 3 then 1 else 2 * bonus m) := by
  have eq : ∑ i, bits (bin m i) = B m (m+1) :=
    Fin.sum_univ_eq_sum_range (fun i => bits (m.choose i)) _
  rw [eq,show D (bin m) = (run (Nat.choose m) (m+1)).1 from D_run _ _]
  by_cases p : 4 ≤ m
  · rw [if_neg (by omega : m ≠ 0),if_neg (by omega : ¬m ≤ 3)]
    exact run_full p
  have b₄ : bits 4 = 2 := bits_pow 2
  have b₅ : bits 5 = 3 := bits_succ 2
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl|rfl|rfl|rfl <;>
    simp [B,sum_range_succ,run,step,b₄,b₅,Nat.choose_succ_succ,Nat.choose_zero_right,Nat.choose_self]

#print axioms full_formula
end OrdRanks
