import SharpPacking

/-!
# Maximum component counts and the dimension jump

The parameter of maxChains is the ambient dimension n. The upper and
lower formulas use its suffix dimension N = n - 1.
-/
namespace FourChains
open BooleanExtensions SymmetricChains
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {N M n : ℕ}

def maxChains (n : ℕ) : ℕ := Nat.findGreatest (fun m => Admits (V m) n) (2^n)

theorem le_maxChains (h : Admits (V M) n) : M ≤ maxChains n := by
  have := volume h
  exact Nat.le_findGreatest (P := fun m => Admits (V m) n) (by omega) h

theorem exceeds (n : ℕ) : ¬ Admits (V (maxChains n + 1)) n := by
  intro h
  have := le_maxChains h
  omega

theorem maxChains_spec (hN : 0 < N) : Admits (V (maxChains (N+1))) (N+1) := by
  let P : Packing N (Fin 0) := {
    u := fun _ i => Fin.elim0 i.1
    inside := fun _ i => Fin.elim0 i.1
    rise := fun _ i => Fin.elim0 i
    center := fun i => Fin.elim0 i
    unique := fun _ i => Fin.elim0 i.1
  }
  exact Nat.findGreatest_spec (P := fun m => Admits (V m) (N+1)) (Nat.zero_le _)
    (P.admits hN (Nat.zero_le _))

theorem maxChains_upper (hN : 10 ≤ N) :
    2*maxChains (N+1) + 2 + width N ≤ 2^N :=
  upper_general hN (maxChains_spec (by omega))

theorem even_iff (hN : 10 ≤ N) (even : N % 2 = 0) :
    Admits (V M) (N+1) ↔ 2*M + 2 + width N ≤ 2^N :=
  ⟨upper_general hN,FourChains.even_lower (by omega) even⟩

theorem even_exact (hN : 10 ≤ N) (even : N % 2 = 0) :
    2*maxChains (N+1) + 2 + width N = 2^N := by
  obtain ⟨J,instJ,⟨P⟩,count⟩ := even_packing (by omega) even
  have h := le_maxChains (P.admits (by omega) le_rfl)
  have q := maxChains_upper hN
  unfold width at q ⊢
  omega

theorem even_formula (hN : 10 ≤ N) (even : N % 2 = 0) :
    maxChains (N+1) = (2^N - 2 - N.choose (N/2))/2 := by
  have := even_exact hN even
  unfold width at this
  omega

theorem odd_bounds (hN : 11 ≤ N) (odd : N % 2 = 1) :
    2^N - 4 - 2*width (N-1) ≤ 2*maxChains (N+1) ∧
    2*maxChains (N+1) ≤ 2^N - 2 - width N := by
  have hi := maxChains_upper (N := N) (by omega)
  obtain ⟨J,instJ,⟨P⟩,count⟩ := even_packing (N := N-1) (by omega) (by omega)
  have h := le_maxChains (P.double.admits (by omega) le_rfl)
  rw [show N-1+1=N by omega,Fintype.card_prod,Fintype.card_bool] at h
  have : 2^N = 2^(N-1)*2 := by rw [← pow_succ,show N-1+1=N by omega]
  unfold width at hi ⊢
  omega

/-- A dimension-uniform bound on the excess over the middle layer.
The odd-dimensional gap is controlled without any rounding convention. -/
theorem uniform_gap (hN : 10 ≤ N) :
    2*maxChains (N+1) + 2 + width N ≤ 2^N ∧
    N * 2^N ≤ N * (2*maxChains (N+1) + 4 + width N) + width N := by
  refine ⟨maxChains_upper hN,?_⟩
  by_cases even : N % 2 = 0
  · have := even_exact hN even
    exact (Nat.mul_le_mul_left N (by omega : 2^N ≤
      2*maxChains (N+1) + 4 + width N)).trans (Nat.le_add_right _ _)
  · have lo := (odd_bounds (N := N) (by omega) (by omega)).1
    have gap : N * (2*width (N-1)) = N * width N + width N := by
      have h := odd_gap (N/2)
      rw [show 2*(N/2)+2=N+1 by omega,show 2*(N/2)+1=N by omega,
        show 2*(N/2)=N-1 by omega,add_mul,one_mul] at h
      exact h
    have h := Nat.mul_le_mul_left N (show 2^N ≤
      2*maxChains (N+1) + 4 + 2*width (N-1) by omega)
    rw [mul_add,gap] at h
    rw [mul_add]
    omega

theorem eleven_iff (M : ℕ) : Admits (V M) 11 ↔ M ≤ 385 := by
  have h := even_iff (N := 10) (M := M) (by decide) (by decide)
  have e : width 10 = 252 := by decide +kernel
  rw [e] at h
  exact h.trans (by omega)

theorem maximum_eleven : maxChains 11 = 385 := by
  have h := even_formula (N := 10) (by decide) (by decide)
  have e : Nat.choose 10 (10/2) = 252 := by decide +kernel
  rw [e] at h
  exact h

theorem twelve_at_least (M : ℕ) (hM : M ≤ 770) : Admits (V M) 12 := by
  apply odd_lower (N := 11) (by decide) (by decide)
  rw [show Nat.choose (11-1) ((11-1)/2) = 252 by decide +kernel]
  omega

theorem volume_eleven {M n : ℕ} (hM : 385 ≤ M) (h : Admits (V M) n) : 11 ≤ n := by
  by_contra! hn
  have := (volume h).trans (Nat.pow_le_pow_right (by decide) (show n ≤ 10 by omega))
  omega

theorem dimension_385 : dim (V 385) = 11 := by
  have up := dim_le ((eleven_iff 385).mpr le_rfl)
  exact le_antisymm up (volume_eleven le_rfl dim_spec)

theorem dimension_jump (M : ℕ) (lo : 386 ≤ M) (hi : M ≤ 770) : dim (V M) = 12 := by
  have up := dim_le (twelve_at_least M hi)
  have low := volume_eleven (M := M) (by omega) dim_spec
  have ne : dim (V M) ≠ 11 := by
    intro e
    have h := dim_spec (P := V M)
    rw [e] at h
    have := (eleven_iff M).mp h
    omega
  omega

theorem dimension_386 : dim (V 386) = 12 :=
  dimension_jump 386 le_rfl (by decide)

#print axioms maxChains_spec
#print axioms exceeds
#print axioms even_iff
#print axioms even_exact
#print axioms even_formula
#print axioms odd_bounds
#print axioms uniform_gap
#print axioms maximum_eleven
#print axioms dimension_385
#print axioms dimension_jump
#print axioms dimension_386
end
end FourChains
