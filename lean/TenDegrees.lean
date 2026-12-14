import TenDefect
import TenJump

open TestRounding Finset BooleanExtensions SymmetricChains
open scoped Classical
noncomputable section
namespace Moment
set_option maxHeartbeats 1400000
variable {I V : Type} [Fintype V] [Fintype I]
    {N l r : ℕ} {P : V → Law (Option I)} {i : Option I}
    {L R : Finset V} {A B : V → Finset V} {w p a : ℝ}

def price (q : ℝ) := 1 + 128*q + 8*q*(2+5*q+q^2)
theorem price_pos (q : ℝ) (hq : 0 ≤ q) : 0 < price q := by unfold price;positivity

theorem row_error (inside : ∀ x ∈ L, A x ⊆ R) (back : ∀ y ∈ R, B y ⊆ L)
    (none : Disjoint L R)
    (hl : ∀ x ∈ L, (P x).w i = p) (hr : ∀ y ∈ R, (P y).w i = a)
    (norm : ∀ x ∈ L, w*(A x).card*a = 1)
    (rev : ∀ y ∈ R, w*(B y).card*p = 1)
    (pp : 0 ≤ p) (pl : p ≤ 1) {q n : ℝ} (wp : 0 < w) (np : 0 < n) (qp : 0 < q)
    (deg : ∀ x ∈ L, ((A x).card:ℝ)*w ≤ q) (flag : Bool)
    (near : flag = true → w*n ≤ 8*q ∧ ∀ j ∈ R, ∀ k ∈ R, j ≠ k → (B j ∩ B k).card ≤ 1)
    (far : flag = false → w*n^2 ≤ 128*q) :
    (joint P).avg (fun z => discrepancy L R i z (edge i A B w flag z)) ≤
        L.card * (price q/n) := by
  unfold discrepancy
  rw [sum_avg]
  apply le_trans (sum_le_card_nsmul L _ (price q/n) ?_) (by rw [nsmul_eq_mul])
  intro x hx
  have s j hj := hr j (inside x hx hj)
  have base := norm x hx
  have c (x₀ y : ℝ) (j : x₀=0 ∨ x₀=1) : |x₀*y-x₀| ≤ |y-1| := by
    rcases j with rfl|rfl <;> simp
  have bit (z) : label i z x = 0 ∨ label i z x = 1 := by unfold label;split <;> simp
  simp only [edge_sum (inside x hx)]
  cases flag with
  | true =>
    obtain ⟨f,co⟩ := near rfl
    simp only [if_true]
    apply le_trans ((joint P).avg_le (fun z => c _ _ (bit z))) _
    apply le_trans (avg_corrected (S:=B) s base
      (fun j hj y hy => hl _ (back _ (inside _ hx hj) hy))
      (fun j hj => rev _ (inside _ hx hj))
      (fun j hj => none.symm.mono (inside _ hx) (back _ (inside _ hx hj)))
      (fun j hj k hk => co _ (inside _ hx hj) _ (inside _ hx hk))
      pp pl wp (deg x hx)) _
    rw [le_div_iff₀ np,mul_right_comm]
    unfold price
    linarith [mul_le_mul_of_nonneg_right f (show 0 ≤ 2+5*q+q^2 by positivity)]
  | false =>
    have b := far rfl
    simp only [Bool.false_eq_true,if_false]
    apply le_trans ((joint P).avg_le (fun z => c _ _ (bit z))) _
    apply le_trans (abs_bound (joint P) _ (1/n) (by positivity) (var P i s base)) _
    rw [le_div_iff₀ np,add_mul,one_div,inv_mul_cancel₀ np.ne',div_inv_eq_mul]
    unfold price
    nlinarith [show 0 ≤ 8*q*(2+5*q+q^2) by positivity]

def up (r : ℕ) (X : Cube N) := (layer N r).filter fun Y => X ⊆ Y
def down (l : ℕ) (Y : Cube N) := (layer N l).filter fun X => X ⊆ Y

theorem up_size (e : l ≤ r) {X : Cube N} (h : X ∈ layer N l) :
    (up r X).card = (N-l).choose (r-l) := by
  have z := Route.interval_count X univ (subset_univ X) (k:=r) (by rw [mem_layer.mp h];exact e)
  rw [card_univ,Fintype.card_fin,mem_layer.mp h] at z
  convert z using 2
  ext; simp [up,and_comm]

theorem down_size {Y : Cube N} (h : Y ∈ layer N r) :
    (down l Y).card = r.choose l := by
  have z : down l Y = Y.powersetCard l := by ext; simp [down,mem_powersetCard,and_comm]
  rw [z,card_powersetCard,mem_layer.mp h]

theorem codeg_down (adj : r = l+1) (X : Cube N) (hx : X ∈ layer N r)
    (Y) (hy : Y ∈ layer N r) (ne : X ≠ Y) : (down l X ∩ down l Y).card ≤ 1 := by
  have a := mem_layer.mp hx
  have b := mem_layer.mp hy
  have size : (X ∩ Y).card ≤ l := by
    by_contra! h
    exact ne ((eq_of_subset_of_card_le inter_subset_left (by omega : X.card ≤ (X ∩ Y).card)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  have eq (Z) (h : Z ∈ down l X ∩ down l Y) : Z = X ∩ Y := by
    obtain ⟨⟨u,hx'⟩,⟨_,hy'⟩⟩ := (show _ ∧ _ from
      And.intro (mem_filter.mp (mem_inter.mp h).1) (mem_filter.mp (mem_inter.mp h).2))
    exact eq_of_subset_of_card_le (subset_inter hx' hy') (size.trans_eq (mem_layer.mp u).symm)
  exact card_le_one.mpr fun Z h W hw => (eq _ h).trans (eq _ hw).symm

theorem codeg_up (adj : r = l+1) (X : Cube N) (hx : X ∈ layer N l)
    (Y) (hy : Y ∈ layer N l) (ne : X ≠ Y) : (up r X ∩ up r Y).card ≤ 1 := by
  have a := mem_layer.mp hx
  have b := mem_layer.mp hy
  have size : r ≤ (X ∪ Y).card := by
    by_contra! h
    exact ne ((eq_of_subset_of_card_le subset_union_left (by omega : (X ∪ Y).card ≤ X.card)).trans
      (eq_of_subset_of_card_le subset_union_right (by omega)).symm)
  have eq (Z) (h : Z ∈ up r X ∩ up r Y) : X ∪ Y = Z := by
    obtain ⟨u,hx'⟩ := mem_filter.mp (mem_inter.mp h).1
    obtain ⟨_,hy'⟩ := mem_filter.mp (mem_inter.mp h).2
    exact eq_of_subset_of_card_le (union_subset hx' hy') ((mem_layer.mp u).le.trans size)
  exact card_le_one.mpr fun Z h W hw => (eq _ h).symm.trans (eq _ hw)

end Moment
