import LongPacking
import LongSharp

/-! Maximal copy counts, both without and with prescribed skeleton labels. -/
namespace LongChains
open Finset BooleanExtensions SymmetricChains
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {k M n N : ℕ}

def maxRows (n k : ℕ) :=
  Nat.findGreatest (fun M => Admits (Original k M) n) (2^n)

/-- Ambient dimension N+1, including the distinguishing bit. -/
def standardMax (N k : ℕ) :=
  Nat.findGreatest (Standard N k) (2^(N+1))

theorem volume (h : Admits (Original k M) n) : 2*k*M+4 ≤ 2^n := by
  obtain ⟨f,hf⟩ := h
  have q := Fintype.card_le_of_injective f hf.1
  rw [card_V,Fintype.card_finset,Fintype.card_fin] at q
  omega

theorem le_maxRows (hk : 0 < k) (h : Admits (Original k M) n) : M ≤ maxRows n k := by
  have le := volume h
  have small : M ≤ 2^n := by nlinarith
  exact Nat.le_findGreatest (P:=fun M => Admits (Original k M) n) small h

theorem le_standardMax (hk : 0 < k) (h : Standard N k M) : M ≤ standardMax N k := by
  have le := volume h.admits
  have small : M ≤ 2^(N+1) := by nlinarith
  exact Nat.le_findGreatest (P:=Standard N k) small h

theorem standard_spec (hn : 0 < N) (k : ℕ) : Standard N k (standardMax N k) :=
  Nat.findGreatest_spec (P:=Standard N k) (Nat.zero_le _) (standard_zero hn k)

theorem max_spec (hn : 0 < N) (k : ℕ) : Admits (Original k (maxRows (N+1) k)) (N+1) :=
  Nat.findGreatest_spec (P:=fun M => Admits (Original k M) (N+1))
    (Nat.zero_le _) (standard_zero hn k).admits

theorem exceeds (n : ℕ) (hk : 0 < k) :
    ¬ Admits (Original k (maxRows n k+1)) n :=
  fun h => Nat.not_succ_le_self _ (le_maxRows hk h)

theorem standard_le_max (hn : 0 < N) (hk : 0 < k) : standardMax N k ≤ maxRows (N+1) k :=
  le_maxRows hk (standard_spec hn k).admits

def rectWidth (N : ℕ) := width (N-N/2) * width (N/2)

/-- The rounding term can be kept at (k-1)^2 per rectangle. -/
theorem standard_lower (hn : 0 < N) (hk : 0 < k) :
    2^N ≤ k*standardMax N k + (k-1)*width N + (k-1)^2*rectWidth N + 2*k := by
  have e : N-N/2+N/2 = N := by omega
  obtain ⟨M,h,b⟩ := Tiling.lower (N-N/2) (N/2) (by omega) hk
  rw [e] at h b
  have t := Nat.mul_le_mul_left k (le_standardMax hk h)
  unfold rectWidth
  omega

theorem max_shift (hn : 0 < N) {t : ℕ} (kt : t < k) (fit : k+t-1 ≤ N+1) :
    (k-t)*maxRows (N+1) k + middle N (k+t-1) ≤ 2^N := by
  obtain ⟨f,hf⟩ := max_spec hn k
  exact (toFamily f hf).any_band kt (ranks_le fit)

theorem max_shift_two {t : ℕ} (kt : t < k) (fit : k+t+2 ≤ N) :
    (k-t)*maxRows (N+1) k + middle N (k+t-1) + 2 ≤ 2^N := by
  obtain ⟨f,hf⟩ := max_spec (show 0 < N by omega) k
  exact (toFamily f hf).obstruction (l:=start N (k+t-1)) kt
    (by unfold start; omega) (by unfold start; omega) (by omega)

/-- Both sides of equation (2) in the obstruction appendix. -/
theorem maximum_bounds (hk : 2 ≤ k) (fit : k+2 ≤ N) :
    2^N ≤ k*maxRows (N+1) k + (k-1)*width N + (k-1)^2*rectWidth N + 2*k ∧
    k*maxRows (N+1) k + middle N (k-1) + 2 ≤ 2^N := by
  have pn : 0 < N := by omega
  have pk : 0 < k := by omega
  have a := Nat.mul_le_mul_left k (standard_le_max pn pk)
  have b := standard_lower pn pk
  exact ⟨by omega,by simpa using max_shift_two (N:=N) (t:=0) pk (by omega)⟩

#print axioms maximum_bounds
#print axioms max_shift
#print axioms exceeds
end
end LongChains
