import TenStarts
import TenRoute
import TenColor

/-! The joint prefix / starting-rank choice with no dependence on the
number of prefixes. -/
open Finset BooleanExtensions Blocks
open scoped Classical
noncomputable section
namespace Route
set_option maxHeartbeats 1550000
variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I]
    {A : Set P} (idx : A → I) {m r h : ℕ} {g : P → Cube r}
    {w : I → (P → Cube r) → ℝ} {L : ℝ}

abbrev Choice (P : Type) (r m h : ℕ) := (P → Cube r) × Start m h
abbrev Cell (r m : ℕ) := Cube r × Fin (m+1)

def joint (w : I → (P → Cube r) → ℝ) (i : I) (a : Choice P r m h) : ℝ :=
  w i a.1 * pr a.2

omit [PartialOrder P] [Fintype I] in
theorem joint_prob (space : span h + 2*edge m ≤ m) (hw : Stochastic w) :
    Stochastic (joint (m:=m) (h:=h) w) := by
  constructor
  · exact fun i a => mul_nonneg (hw.1 i _) (by unfold pr;positivity)
  · intro i
    simp only [Fintype.sum_prod_type,joint,← mul_sum,pr_total space,mul_one,hw.2]

def useCell (q : A → ℕ) (i : I) (a : Choice P r m h) (y : Cell r m) : ℝ :=
  ∑ x : A, if (idx x = i ∧ a.1 x.val = y.1) ∧ offset a.2 (q x) = y.2.val then 1 else 0

omit [PartialOrder P] [Fintype I] in
theorem use_mass (space : span h + 2*edge m ≤ m)
    {q : A → ℕ} (qh : ∀ x, q x ≤ h) (i : I) (a : Choice P r m h) :
    ∑ y, useCell idx q i a y = ((univ.filter fun x => idx x = i).card:ℝ) := by
  unfold useCell
  rw [sum_comm]
  have one (x : A) :
      ∑ y : Cell r m, (if (idx x = i ∧ a.1 x.val = y.1) ∧ offset a.2 (q x) = y.2.val
        then (1:ℝ) else 0) = if idx x = i then 1 else 0 := by
    have le := (ok_range a.2 space (q x) (qh x)).2
    let j : Fin (m+1) := ⟨offset a.2 (q x),by omega⟩
    rw [sum_eq_single_of_mem (a.1 x.val,j) (mem_univ _)]
    · simp [j]
    · rintro ⟨v,l⟩ _ ne
      apply if_neg
      exact fun e => ne (Prod.ext e.1.2.symm (Fin.ext e.2.symm))
  simp only [one,sum_boole]

omit [PartialOrder P] [Fintype I] in
theorem per_option (space : span h + 2*edge m ≤ m)
    {q : A → ℕ} (qh : ∀ x, q x ≤ h) (i : I) (f : P → Cube r) (y : Cell r m) :
    ∑ j : Start m h, pr j * useCell idx q i (f,j) y ≤
      demand idx i f y.1 * ((m.choose y.2.val:ℝ) / volume m h) := by
  unfold useCell demand
  simp only [mul_sum,← sum_boole]
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro x _
  exact point_cost space _ (qh x) y.2.val (idx x = i ∧ f x.val = y.1)

theorem mean (space : span h + 2*edge m ≤ m)
    {q : A → ℕ} (qh : ∀ x, q x ≤ h) (hf : Feasible idx g w L) (y : Cell r m) :
    Blocks.load (useCell idx q) (joint (h:=h) w) y ≤
      L*((m.choose y.2.val:ℝ)/volume m h) := by
  have bd : Blocks.load (demand idx) w y.1 ≤ L :=
    (le_add_of_nonneg_left (show 0 ≤ occupied A g y.1 from Nat.cast_nonneg _)).trans (hf.bound _)
  apply le_trans _ (mul_le_mul_of_nonneg_right bd (by positivity))
  unfold Blocks.load
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_le_sum
  intro f _
  simp only [joint,mul_assoc,← mul_sum]
  exact mul_le_mul_of_nonneg_left (per_option idx space qh i f y) (hf.prob.1 _ _)

omit [PartialOrder P] in
theorem count_cells (q : A → ℕ) (d : I → Choice P r m h) (y : Cell r m) :
    ∑ i, useCell idx q i (d i) y =
      ((univ.filter fun x => (d (idx x)).1 x.val = y.1 ∧
        offset (d (idx x)).2 (q x) = y.2.val).card : ℝ) := by
  unfold useCell
  rw [sum_comm]
  have e (x : A) : (∑ i, if (idx x = i ∧ (d i).1 x.val = y.1) ∧
      offset (d i).2 (q x) = y.2.val then (1:ℝ) else 0) =
      if (d (idx x)).1 x.val = y.1 ∧ offset (d (idx x)).2 (q x) = y.2.val then 1 else 0 := by
    rw [sum_eq_single_of_mem (idx x) (mem_univ _)]
    · simp
    · exact fun i _ ne => if_neg (fun eq => ne eq.1.1.symm)
  simp only [e,sum_boole]

theorem assign (hd : Decomposition idx h) (hh : 1 ≤ h) (hf : Feasible idx g w L)
    (hm : 2^30 ≤ m) (space : span h + 2*edge m ≤ m) (cap : L ≤ allowance m h) :
    ∃ (f : I → P → Cube r) (t : A → ℕ),
      (∀ i, Monotone (f i) ∧ ∀ z, z ∉ A → f i z = g z) ∧
      StrictMono t ∧ Schedule idx (fun x => f (idx x) x.val) t m := by
  obtain ⟨q,hq,inj,lt⟩ := local_numbering idx hd hh
  have qh (x) := (hq x).2
  have mass (i : I) (a : Choice P r m h) : ∑ y, useCell idx q i a y ≤ (h:ℝ) := by
    rw [use_mass idx space qh]
    exact_mod_cast hd.small i
  obtain ⟨d,pos,bd⟩ := Blocks.float (useCell idx q) (h:ℝ) (Nat.cast_nonneg _)
    (by intro i j v;unfold useCell;apply sum_nonneg;intros;split <;> norm_num)
    mass _ (joint_prob space hf.prob)
  let f i := (d i).1
  let t x := offset (d (idx x)).2 (q x)
  have range (x) : edge m ≤ t x ∧ t x + edge m ≤ m :=
    ok_range (d (idx x)).2 space _ (qh x)
  have full (x y : A) (e : idx x = idx y) :
      t x < t y ↔ q x < q y := by
    have := (hq x).1
    have := (hq y).1
    unfold t offset
    rw [e]
    omega
  refine ⟨f,t,?_,?_,⟨?_,?_,?_,?_⟩⟩
  · intro i
    have p := pos i
    unfold joint at p
    have pw : 0 < w i (d i).1 := lt_of_le_of_ne (hf.prob.1 _ _)
      (fun e => by rw [← e,zero_mul] at p;exact lt_irrefl _ p)
    exact hf.valid _ _ pw
  · intro x y xy
    have e := hd.component x y xy.le
    exact (full x y e).mpr (lt x y e xy)
  · intro x
    have z := range x
    unfold edge at z
    omega
  · intro x y e eq
    apply inj x y e
    have := full x y e
    have := full y x e.symm
    omega
  · intro x y e xy
    unfold t offset at xy ⊢
    rw [e] at xy ⊢
    omega
  · intro u j jm
    let y : Cell r m := (u,⟨j,Nat.lt_succ_of_le jm⟩)
    by_cases ex : ∃ x, t x = j
    · obtain ⟨x,rfl⟩ := ex
      have b := bd y
      rw [count_cells] at b
      exact b.trans ((add_le_add_right (mean idx space qh hf y) _).trans
        (margin hm space (range x).1 (range x).2 cap))
    · have nil : (univ.filter fun x => f (idx x) x.val = u ∧ t x = j) = ∅ := by
        exact eq_empty_of_forall_not_mem (fun x h => ex ⟨x,(mem_filter.mp h).2.2⟩)
      rw [nil,card_empty,Nat.cast_zero]
      have le : (11:ℝ) ≤ m := by exact_mod_cast (by omega : 11 ≤ m)
      exact mul_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr le)) (by positivity)

theorem packing (hd : Decomposition idx h) (hh : 1 ≤ h) (hf : Feasible idx g w L)
    (hm : 2^30 ≤ m) (space : span h + 2*edge m ≤ m) (cap : L ≤ allowance m h) :
    Admits P (r+m) := by
  obtain ⟨f,t,valid,mt,sch⟩ := assign idx hd hh hf hm space cap
  obtain ⟨z,rk,com,inj⟩ := sch.route hm
  refine glue idx hd hf.key f valid z ?_ ?_ inj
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

#print axioms packing
end Route
