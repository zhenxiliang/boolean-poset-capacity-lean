import ProbHeightAxes

/-! Counting discarded and truncated chain segments without asymptotic notation. -/
namespace HeightRounding.Chains
open Finset SymmetricChains BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {n H u T : ℕ} (D : Chains n)

private theorem step_loss {j : ℕ} (fit : n ≤ 4*(j+1)) (hj : j < n/2)
    (lo : n ≤ 2*j + 2*T + 1) :
    n * n.choose (j+1) ≤ n * n.choose j + 8*T*width n := by
  have a : n.choose j ≤ n.choose (j+1) := Nat.choose_le_succ_of_lt_half_left (by omega)
  have b := Nat.choose_succ_right_eq n j
  have d : n-j ≤ j+1+2*T := by omega
  have w : n.choose j ≤ width n := Nat.choose_le_middle _ _
  nlinarith only [a,fit,b,Nat.mul_le_mul_left (n.choose j) d,Nat.mul_le_mul_left T w]

theorem choose_loss (fit : 4*T ≤ n) :
    n * width n ≤ n * n.choose (n/2-T) + 8*T^2*width n := by
  let i := n/2-T
  have go (j) (hj : i ≤ j) (hi : j ≤ n/2) :
      n * n.choose j ≤ n * n.choose i + (j-i)*(8*T*width n) := by
    induction j,hj using Nat.le_induction with
    | base => simp
    | succ j h ih =>
      have s := step_loss (n:=n) (j:=j) (T:=T) (by unfold i at *;omega) (by omega)
        (by unfold i at *;omega)
      rw [show j+1-i = j-i+1 by omega,Nat.add_mul,one_mul,←add_assoc]
      exact s.trans (Nat.add_le_add_right (ih (by omega)) _)
  have v := go (n/2) (by unfold i;omega) le_rfl
  rw [show n/2-i=T by unfold i;omega] at v
  unfold width i at *
  exact v.trans (by apply le_of_eq;ring)

private theorem rank_chains (fit : 4*T ≤ n) :
    n.choose (n/2-T) ≤ (univ.filter fun i => T ≤ D.len i).card := by
  let j := n/2-T
  let S := univ.filter fun i => T ≤ D.len i
  let f := fun i => D.z i (j-D.lo i)
  have sub : (univ : Cube n).powersetCard j ⊆ S.image f := by
    intro X hx
    obtain ⟨a,b⟩ := mem_powersetCard.mp hx
    obtain ⟨i,k,hk,rfl⟩ := D.cover X a
    rw [D.rank _ _ hk] at b
    have z := D.symm i
    rw [card_univ,Fintype.card_fin] at z
    have e : j-D.lo i = k := by omega
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,by unfold f; rw [e]⟩
    unfold j at b
    omega
  have c := (card_le_card sub).trans card_image_le
  rw [card_powersetCard,card_univ,Fintype.card_fin] at c
  exact c

theorem short_loss (hu : 8 ≤ u) (fit : u^3 ≤ n) :
    (univ.filter fun i => ¬2*u ≤ D.len i).card * (2*u) ≤ 64 * width n := by
  have pu : 0 < u := by omega
  have b0 : 8 ≤ u^2 := by nlinarith
  have f : 4*(2*u) ≤ n := by linarith only [Nat.mul_le_mul_left u b0,fit]
  have pn : 0 < n := by omega
  have a := D.rank_chains f
  have b := choose_loss f
  have c := filter_card_add_filter_neg_card_eq_card (s := univ) (fun i => 2*u ≤ D.len i)
  rw [card_univ,D.count,card_univ,Fintype.card_fin] at c
  let k := (univ.filter fun i => ¬2*u ≤ D.len i).card
  have e : k + n.choose (n/2-2*u) ≤ width n := by unfold k width; omega
  have y : n*k ≤ 8*(2*u)^2*width n := by
    nlinarith only [Nat.mul_le_mul_left n e,b]
  apply Nat.le_of_mul_le_mul_left _ pn
  change n * (k*(2*u)) ≤ _
  linarith only [Nat.mul_le_mul_right (2*u) y,Nat.mul_le_mul_right (width n) fit]

theorem length_bound (hu : 8 ≤ u) (fit : u^3 ≤ n) (shift : 3*H ≤ u) :
    2^n ≤ D.length H u + (3*H+64)*width n := by
  let S := fun i => ∑ j : Fin ((D.len i-3*H)/u), (Seg.slice (D.len i-3*H) u j).len
  have c (i : D.I) :
      D.len i ≤ S i + 3*H + if ¬2*u ≤ D.len i then 2*u else 0 := by
    split
    · omega
    · unfold S
      rw [Seg.slice_total (by omega) (by omega)]
      omega
  have a := sum_le_sum (s:=univ) (fun i _ => c i)
  have len : ∑ i, D.len i = 2^n := by
    rw [sum_lengths D.len D.z univ (fun _ _ _ => mem_univ _) D.unique
      (fun X _ => D.cover X (subset_univ _)),card_univ,Fintype.card_finset,Fintype.card_fin]
  have e : ∑ i, S i = D.length H u := by
    rw [length,Fintype.sum_sigma];rfl
  rw [len,sum_add_distrib,sum_add_distrib,e,←sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_univ,D.count,card_univ,Fintype.card_fin] at a
  unfold width at *
  linarith only [a,show _ ≤ 64 * n.choose (n/2) from D.short_loss hu fit]

end
end HeightRounding.Chains
