import Prob13Route
import ProbHeightAssign
import ProbEstimateBand

/-! Exact budget at spacing 13, with the o(m^(-1/2)) relative remainder. -/
namespace Step13
open Finset BooleanExtensions Blocks Real Filter
open Route (edge coreWidth core_tail)
open HeightRounding (volume weight ranks)
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1100000
variable {m k h s : ℕ}

def span (h : ℕ) := 13*(h-1)
def allowance (m h : ℕ) := (1-12*loss m) * volume m (span h)
def remainder (m : ℕ) := 4/(m:ℝ) + 12*loss m

theorem margin (hm : Big m) (space : span h + 2*edge m ≤ m)
    (left : edge m ≤ k) (right : k + edge m ≤ m)
    {L : ℝ} (cap : L ≤ allowance m h) :
    L*((m.choose k:ℝ) / volume m (span h)) + h ≤ (1-11*loss m)*m.choose k := by
  have mp := hm.mp
  have big := hm.1
  have hn : h ≤ m := by unfold span at space;omega
  have a := hm.huge (k:=k) (n:=m) (by unfold edge at left;omega)
    (by unfold edge at right;omega)
  have ub : (h:ℝ) ≤ (m.choose k:ℝ)/m := by
    apply (le_div_iff₀ mp).mpr
    apply le_trans _ (hm.D_low.trans a)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) mp.le
  have eps : (1:ℝ)/m ≤ loss m := by
    rw [loss,←root_eq m]
    exact one_div_le_one_div_of_le (pow_pos hm.pos _) (pow_le_pow_right₀ hm.one (by decide))
  have vp : 0 < (volume m (span h):ℝ) := Nat.cast_pos.mpr (HeightRounding.vol_pos space)
  apply (add_le_add (mul_le_mul_of_nonneg_right cap (by positivity :
    0 ≤ (m.choose k:ℝ)/volume m (span h))) ub).trans
  rw [allowance,mul_assoc,mul_div_cancel₀ _ vp.ne']
  have e := mul_le_mul_of_nonneg_right eps (Nat.cast_nonneg (m.choose k) : (0:ℝ) ≤ _)
  simp only [div_eq_mul_inv] at e ⊢
  linarith only [e]

variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I]
    {A : Set P} (idx : A → I) {r : ℕ} {g : P → Cube r}
    {w : I → (P → Cube r) → ℝ} {L : ℝ}

theorem packing (hd : Decomposition idx h) (hh : 1 ≤ h) (hf : Feasible idx g w L)
    (hm : Big m) (space : span h + 2*edge m ≤ m) (cap : L ≤ allowance m h) :
    dim P ≤ r+m := by
  have big := hm.1
  obtain ⟨q,hq,inj,lt⟩ := local_numbering idx hd hh
  let shift := fun x => 13*(q x-1)
  have le (x) : shift x ≤ span h :=
    Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hq x).2 _)
  obtain ⟨f,t,valid,rng,eq,load⟩ := HeightRounding.assign idx hd hf space shift le
  let v := fun x : A => f (idx x) x.val
  have same (x y) (e : idx x = idx y) : t x + 13*q y = t y + 13*q x := by
    have b := eq x y e
    unfold shift at b
    have := (hq x).1
    have := (hq y).1
    omega
  have mt : StrictMono t := by
    intro x y xy
    have e := hd.component x y xy.le
    have := lt x y e xy
    have := same x y e
    omega
  have sch : Schedule idx v t m := by
    constructor
    · intro x
      have z := rng x
      unfold edge at z
      omega
    · intro x y e et
      apply inj x y e
      have := same x y e
      omega
    · intro x y e xy
      have := same x y e
      omega
    · intro u j jm
      by_cases ex : ∃ x, t x = j
      · obtain ⟨x,rfl⟩ := ex
        exact (load u _ jm).trans (margin hm space (rng x).1 (rng x).2 cap)
      · have nil : (univ.filter fun x => v x = u ∧ t x = j) = ∅ :=
          eq_empty_of_forall_not_mem (fun x h => ex ⟨x,(mem_filter.mp h).2.2⟩)
        rw [nil,card_empty,Nat.cast_zero]
        exact mul_nonneg (sub_nonneg.mpr hm.loss_small) (by positivity)
  obtain ⟨z,rk,com,unique⟩ := sch.route hm
  apply dim_le
  refine glue idx hd hf.key f valid z ?_ ?_ unique
  · intro x
    have a := sch.range x
    constructor
    · intro e
      have b := rk x
      rw [e,card_empty] at b
      omega
    · intro e
      have b := rk x
      rw [e,card_univ,Fintype.card_fin] at b
      omega
  · intro x y e
    rcases e.eq_or_lt with p|p
    · rw [p]
    exact com x y (hd.component x y e) (mt p)

open LongChains (start middle tails ranks_mono middle_le ranks_card)

private theorem core_start (hs : 2*edge m ≤ m) :
    start m (coreWidth m) = edge m := by unfold start coreWidth; omega

/-- In the left part of the sum we retain rank j, and in the right part rank
j + s. The omitted interval is exactly the standard central band. -/
theorem volume_eq (hs : s + 2*edge m ≤ m) :
    volume m s = ∑ j ∈ LongChains.ranks m (coreWidth m) \ LongChains.ranks m s, m.choose j := by
  let u := start m (s)
  have k : edge m ≤ u ∧ u ≤ m-edge m-s + 1 := by unfold u start; omega
  have mem (j : ℕ) : j ∈ LongChains.ranks m (coreWidth m) \ LongChains.ranks m s ↔
      edge m ≤ j ∧ j ≤ m-edge m ∧ (j < u ∨ u+s ≤ j) := by
    simp only [mem_sdiff,LongChains.ranks,mem_Ico,core_start (show 2*edge m ≤ m by omega)]
    change (edge m ≤ j ∧ j < edge m + coreWidth m) ∧ ¬ (u ≤ j ∧ j < u+s) ↔ _
    unfold coreWidth
    omega
  unfold volume
  apply sum_bij (fun j _ => if j < u then j else j + s)
  · intro j hj
    rw [mem]
    obtain ⟨_,_⟩ := mem_Icc.mp hj
    split <;> omega
  · intro i _ j _ e
    split at e <;> split at e <;> omega
  · intro j hj
    rw [mem] at hj
    by_cases hj' : j < u
    · exact ⟨j,mem_Icc.mpr (by omega),if_pos hj'⟩
    · refine ⟨j-s,mem_Icc.mpr (by omega),?_⟩
      split <;> omega
  · intro j hj
    obtain ⟨_,_⟩ := mem_Icc.mp hj
    unfold weight
    split
    · exact min_eq_left (Route.choose_middle (by omega) (by unfold u start at *; omega))
    · have js : j + s ≤ m := by omega
      apply min_eq_right
      rw [←Nat.choose_symm js]
      exact Route.choose_middle (by unfold u start at *; omega) (by omega)

theorem volume_split (hs : s + 2*edge m ≤ m) :
    volume m s + middle m s + tails m (coreWidth m) = 2^m := by
  have fit : coreWidth m ≤ m+1 := Nat.sub_le _ _
  have sub := ranks_mono (d := s) (by unfold coreWidth; omega) fit
  rw [volume_eq hs]
  have e := sum_sdiff (f := m.choose) sub
  change _ + middle m s = middle m (coreWidth m) at e
  rw [e,tails,Nat.add_sub_of_le (middle_le fit)]

theorem volume_loss (hm : 2^30 ≤ m) (hs : s + 2*edge m ≤ m) :
    (2:ℝ)^m - (s:ℝ)*(m.choose (m/2):ℝ) - 4*(2:ℝ)^m/m ≤ volume m s ∧
    (volume m s:ℝ) ≤ 2^m := by
  have eq : (volume m s:ℝ) + middle m s + tails m (coreWidth m) = 2^m := by
    exact_mod_cast volume_split hs
  have b : middle m s ≤ s * m.choose (m/2) := calc
    _ ≤ ∑ _j ∈ LongChains.ranks m s, m.choose (m/2) :=
      sum_le_sum (fun j _ => Nat.choose_le_middle j m)
    _ = _ := by simp [ranks_card]
  have b' : (middle m s:ℝ) ≤ (s:ℝ) * m.choose (m/2) := by exact_mod_cast b
  constructor
  · linarith only [eq,b',core_tail hm]
  · rw [←eq]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem relative (hm : Big m) (space : span h + 2*edge m ≤ m) :
    (2:ℝ)^m - 13*((h-1:ℕ):ℝ)*m.choose (m/2) - remainder m * 2^m ≤ allowance m h := by
  obtain ⟨a,b⟩ := volume_loss hm.1 space
  simp only [span,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv] at a
  have z := mul_le_mul_of_nonneg_left b hm.loss_pos.le
  unfold remainder allowance
  simp only [div_eq_mul_inv]
  unfold span at z ⊢
  linarith only [a,z]

theorem remainder_limit :
    Tendsto (fun m : ℕ => remainder m * √(m:ℝ)) atTop (𝓝 0) := by
  have r : Tendsto root atTop atTop := root_tends
  have pow (n : ℕ) (e : n ≠ 0) : Tendsto (fun m => (root m)^n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [r.eventually_ge_atTop 1,r.eventually_ge_atTop x] with m a b
    exact b.trans (le_self_pow₀ a e)
  have g := pow 10 (by decide)
  have h := pow 2 (by decide)
  have v := (g.inv_tendsto_atTop.const_mul 4).add (h.inv_tendsto_atTop.const_mul 12)
  norm_num at v
  apply v.congr'
  filter_upwards [big_eventually] with m hm
  have hp := hm.pos
  have sq : √(m:ℝ) = root m ^ 10 := by rw [power,sqrt_eq_rpow];norm_num
  rw [sq,remainder,loss,←root_eq m]
  field_simp
  ring

/-- The step-13 sufficient condition, with an unconditional eventual threshold. -/
theorem optimized : ∀ᶠ m : ℕ in atTop, ∀ {P I : Type} [PartialOrder P] [Fintype P] [Fintype I]
    {A : Set P} (idx : A → I) {r h : ℕ} {g : P → Cube r}
    {w : I → (P → Cube r) → ℝ} {L : ℝ}, Decomposition idx h → 1 ≤ h →
    Feasible idx g w L → span h + 2*edge m ≤ m →
    L ≤ (1 - 12*(m:ℝ)^(-(3/5:ℝ))) * volume m (13*(h-1)) → dim P ≤ r+m := by
  filter_upwards [big_eventually] with m hm P I po fp fi A idx r h g w L hd hh hf space cap
  exact packing idx hd hh hf hm space (by rw [allowance,loss_eq];exact cap)

#print axioms packing
#print axioms relative
#print axioms remainder_limit
#print axioms optimized
end
end Step13
