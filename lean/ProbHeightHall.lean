import ProbHeightCoarse

/-! Hall's theorem on the full label set. -/
namespace HeightRounding
open Finset BooleanExtensions Blocks
open Route (edge)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {P I X Z : Type} [Fintype I] [Fintype X] [Fintype Z] {m n H h r d t : ℕ}

def combine (n m : ℕ) : Cube n × Cube m ≃ Cube (n+m) :=
  (BooleanExtensions.split (Fintype.equivOfCardEq (by simp))).symm

theorem combine_le (a b : Cube n × Cube m) :
    combine n m a ⊆ combine n m b ↔ a.1 ⊆ b.1 ∧ a.2 ⊆ b.2 := by
  unfold combine
  rw [split_le (Fintype.equivOfCardEq (by simp) : Fin n ⊕ Fin m ≃ Fin (n+m))]
  simp

theorem combine_mid (a : Cube n × Cube m) (lo : a.1 ≠ ∅) (hi : a.1 ≠ univ) :
    combine n m a ≠ ∅ ∧ combine n m a ≠ univ := by
  constructor
  · intro e
    have s : combine n m a ⊆ combine n m (∅,∅) := by rw [e]; exact empty_subset _
    exact lo (subset_empty.mp ((combine_le _ _).mp s).1)
  · intro e
    have s : combine n m (univ,univ) ⊆ combine n m a := by rw [e]; exact subset_univ _
    exact hi (Subset.antisymm (subset_univ _) ((combine_le _ _).mp s).1)

namespace Charts
variable (C : Charts n H h d)

theorem hall (M : X → Z → ℝ) (v : X → Cube n)
    (nn : ∀ x z, 0 ≤ M x z) (mass : ∀ x, ∑ z, M x z = 1)
    (bound : ∀ z (S : Finset (Cube n)), ∑ x, M x z * C.safe S (v x) ≤ (S.card:ℝ)) :
    ∃ F : X → Z × Cube n, Function.Injective F ∧
      ∀ x, 0 < M x (F x).1 ∧ C.close (v x) (F x).2 := by
  let N := fun x => univ.filter fun p : Z × Cube n => 0 < M x p.1 ∧ C.close (v x) p.2
  have h (s : Finset X) : s.card ≤ (s.biUnion N).card := by
    let U := s.biUnion N
    let S := fun z => univ.filter fun y => (z,y) ∈ U
    have sizes : (∑ z, (S z).card) = U.card := by
      have e := Fintype.sum_prod_type (fun p : Z × Cube n => if p ∈ U then (1:ℕ) else 0)
      simpa [S,sum_boole] using e.symm
    have one (z) (x) (hx : x ∈ s) : M x z ≤ M x z * C.safe (S z) (v x) := by
      rcases (nn x z).eq_or_lt with eq|pos
      · rw [←eq,zero_mul]
      · have sub : ∀ y, C.close (v x) y → y ∈ S z := fun y hy =>
          mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨x,hx,mem_filter.mpr
            ⟨mem_univ _,pos,hy⟩⟩⟩
        rw [safe,if_pos sub,mul_one]
    have b (z) : ∑ x ∈ s, M x z ≤ ((S z).card:ℝ) := by
      apply (sum_le_sum (one z)).trans
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
        mul_nonneg (nn x z) (C.safe_nn _ _)).trans (bound _ _)
    have r := sum_le_sum (s:=univ) (fun z _ => b z)
    rw [sum_comm,←Nat.cast_sum,sizes] at r
    simp only [mass,sum_const,nsmul_eq_mul,mul_one] at r
    exact_mod_cast r
  obtain ⟨F,inj,hF⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp h
  exact ⟨F,inj,fun x => (mem_filter.mp (hF x)).2⟩

variable [PartialOrder P] [Fintype P]
    {A : Set P} (idx : A → I) {g : P → Cube r}
    {w : I → (P → Cube r) → ℝ} {L : ℝ}

theorem pack (hd : Decomposition idx h) (hf : Feasible idx g w L)
    (height : ¬OrdRanks.HasChain A (H+1)) (hm : 8 ≤ m)
    (hh : 1 ≤ h) (Hh : H ≤ h) (pa : 0 < C.area)
    (ht : t ≤ edge m) (bp : (2*h)^400 ≤ size t)
    (space : gap t H + 2*edge m ≤ m) (cap : L ≤ C.limit m t) :
    dim P ≤ r+(m+n) := by
  obtain ⟨j,mono⟩ := OrdRanks.height_rank height
  let q := fun x => 2*t * (j x).val
  have qh (x) : q x ≤ gap t H := Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (j x).isLt)
  obtain ⟨f,l,valid,rng,eq,ld⟩ := assign idx hd hf space q qh
  let v := fun x : A => f (idx x) x.val
  have lo (x) := ht.trans (rng x).1
  have hi (x) : l x+t ≤ m := (Nat.add_le_add_left ht _).trans (rng x).2
  have vp : (0:ℝ) < volume m (gap t H) := Nat.cast_pos.mpr (vol_pos space)
  let u := 2^d * Box.base h
  let cell := (1 - (H:ℝ)*(h/(u:ℝ)^2)) * C.area
  have req (z : Label r m) :
      ((requests v l z.1 z.2.card).card:ℝ) / (m.choose z.2.card:ℝ) ≤ cell := by
    have kn : z.2.card ≤ m := by simpa using card_le_univ z.2
    have big : (1:ℝ) ≤ m.choose z.2.card := by
      exact_mod_cast (show 1 ≤ m.choose z.2.card from Nat.choose_pos kn)
    have b := ld z.1 _ kn
    rw [div_le_iff₀ (by linarith : (0:ℝ) < m.choose z.2.card)]
    apply b.trans
    have c : L ≤ (cell-h)*volume m (gap t H) := cap
    apply (add_le_add_right (mul_le_mul_of_nonneg_right c
      (by positivity : (0:ℝ) ≤ m.choose z.2.card / (volume m (gap t H):ℝ))) h).trans
    rw [mul_assoc,mul_div_cancel₀ _ vp.ne']
    nlinarith only [mul_le_mul_of_nonneg_left big (Nat.cast_nonneg h : (0:ℝ) ≤ h)]
  obtain ⟨ρ,τ,p,ph,bd⟩ := C.coarse idx j v l hh Hh pa hd.small lo hi bp req
  let M := fun x z => demand (v x) (l x) t z (ρ (idx x))
  let V := fun x => C.center (τ (idx x)) (j x) (p (idx x))
  obtain ⟨F,inj,pos⟩ := C.hall M V (fun _ _ => (demand_range _ _ _ _ _).1)
    (fun x => demand_total _ (lo x) (hi x) _) bd
  have pref (x) : v x = (F x).1.1 := (demand_pos (pos x).1).1
  have sh (x) : 0 < share (l x) t (ρ (idx x)) (F x).1.2 := (demand_pos (pos x).1).2
  let z := fun x => combine m n ((F x).1.2,(F x).2)
  apply dim_le
  apply glue idx hd hf.key f valid z
  · intro x
    have b := rng x
    unfold edge at b
    have a := share_card (sh x)
    apply combine_mid
    · dsimp only;intro e; rw [e,card_empty] at a; omega
    · dsimp only;intro e; rw [e,card_univ,Fintype.card_fin] at a; omega
  · intro x y le
    rcases le.eq_or_lt with e|lt
    · rw [e]
    have e := hd.component x y le
    apply (combine_le _ _).mpr
    constructor
    · have sh' := sh x
      rw [e] at sh'
      apply share_order sh' (sh y)
      have a := eq x y e
      have b := Nat.mul_le_mul_left (2*t) (show (j x).val+1 ≤ (j y).val from mono lt)
      rw [Nat.mul_add,Nat.mul_one] at b
      unfold q at a
      omega
    · have c := (pos x).2
      unfold V at c
      rw [e] at c
      exact C.rise _ _ (ph (idx y)) _ _ (mono lt) _ _ c (pos y).2
  · intro x y px eq
    have a := (combine m n).injective eq
    exact inj (Prod.ext (Prod.ext ((pref x).symm.trans (px.trans (pref y))) (Prod.mk.inj a).1)
      (Prod.mk.inj a).2)

#print axioms pack
end Charts
end
end HeightRounding
