import BlocksLP

/-! A fractional assignment in which every row chooses a common column for
its whole component. The rows may have different cardinalities. -/
namespace Blocks
open BooleanExtensions Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I]
    {A : Set P} (idx : A → I) {r : ℕ} {g : P → Cube r}

theorem occ_one (hg : OnSkeleton A g) (v : Cube r) : occupied A g v ≤ 1 := by
  unfold occupied
  norm_cast
  apply card_le_one.mpr
  intro x hx y hy
  have a := mem_filter.mp hx
  have b := mem_filter.mp hy
  exact hg.1 ((mem_sk _ _).mp a.1) ((mem_sk _ _).mp b.1) (a.2.trans b.2.symm)

theorem slack_plan (hg : OnSkeleton A g) (T : Finset (Cube r)) (L : ℝ) (l : 1 ≤ L)
    (N : 0 < (Fintype.card A : ℝ))
    (capacity : (Fintype.card A : ℝ) + ∑ v ∈ T, occupied A g v = T.card * L)
    (F : Cube r → P → Cube r)
    (good : ∀ v ∈ T, Monotone (F v) ∧ ∀ z, z ∉ A → F v z = g z)
    (flat : ∀ v ∈ T, ∀ x : A, F v x = v) :
    ∃ w, Feasible idx g w L := by
  let p (v) := (L - occupied A g v) / (Fintype.card A : ℝ)
  have pos v : 0 ≤ p v :=
    div_nonneg (sub_nonneg.mpr ((occ_one hg v).trans l)) N.le
  have tot : ∑ v ∈ T, p v = 1 := by
    unfold p
    rw [← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,← capacity,
      add_sub_cancel_right,div_self N.ne']
  let w : I → (P → Cube r) → ℝ := fun _ f =>
    ∑ v ∈ T, if F v = f then p v else 0
  have prob : Stochastic w := by
    constructor
    · intro i f
      exact sum_nonneg (fun v _ => by split; exact pos v; exact le_rfl)
    · intro i
      unfold w
      rw [sum_comm]
      simpa only [sum_ite_eq,mem_univ,ite_true] using tot
  refine ⟨w,hg,prob,?_,?_⟩
  · intro i f hf
    obtain ⟨v,hv,ne⟩ := exists_ne_zero_of_sum_ne_zero hf.ne'
    split at ne
    · rename_i e
      exact e ▸ good v hv
    · exact (ne rfl).elim
  intro y
  have row (i) : ∑ f, w i f * demand idx i f y =
      ∑ v ∈ T, p v * demand idx i (F v) y := by
    simp only [w,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  have col v (hv : v ∈ T) : ∑ i, demand idx i (F v) y =
      if v = y then (Fintype.card A:ℝ) else 0 := by
    by_cases e : v = y
    · subst y
      simp only [demand,flat _ hv,and_true,if_true]
      rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter _ univ idx]
      simp
    · simp [demand,flat _ hv,e]
  have z : load (demand idx) w y =
      if y ∈ T then p y * (Fintype.card A:ℝ) else 0 := by
    simp only [load,row]
    rw [sum_comm]
    calc
      _ = ∑ v ∈ T, if v = y then p v * (Fintype.card A:ℝ) else 0 := by
        apply sum_congr rfl
        intro v hv
        rw [← mul_sum,col v hv,mul_ite,mul_zero]
      _ = _ := by rw [sum_ite_eq']
  rw [z]
  split
  · unfold p
    rw [div_mul_cancel₀ _ N.ne']
    linarith
  · rw [add_zero]
    exact (occ_one hg y).trans l
end
end Blocks
