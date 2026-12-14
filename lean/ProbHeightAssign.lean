import ProbHeightWindow

/-! Joint prefix and starting-rank assignment with arbitrary offsets between
zero and s. Several vertices in one component can share an offset. -/
namespace HeightRounding
open Finset BooleanExtensions Blocks
open Route (edge Cell)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

def ranks (m s : ℕ) := Icc (edge m) (m-edge m-s)
def weight (m s k : ℕ) := min (m.choose k) (m.choose (k+s))
def volume (m s : ℕ) := ∑ k ∈ ranks m s, weight m s k
abbrev Start (m s : ℕ) := ↥(ranks m s)
abbrev Choice (P : Type) (r m s : ℕ) := (P → Cube r) × Start m s

variable {m s r h t k : ℕ}

def pr (j : Start m s) : ℝ := weight m s j.val / (volume m s : ℝ)

theorem vol_pos (space : s + 2*edge m ≤ m) : 0 < volume m s := by
  have mem : edge m ∈ ranks m s := mem_Icc.mpr (by omega)
  have wp : 0 < weight m s (edge m) :=
    lt_min (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  exact wp.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) mem)

theorem ok_range (j : Start m s) (space : s + 2*edge m ≤ m) (q : ℕ) (qh : q ≤ s) :
    edge m ≤ j.val + q ∧ j.val + q + edge m ≤ m := by
  have cuts := mem_Icc.mp j.property
  omega

theorem pr_total (space : s + 2*edge m ≤ m) : ∑ j : Start m s, pr j = 1 := by
  have pos := Nat.cast_pos (α:=ℝ) |>.mpr (vol_pos space)
  unfold pr
  rw [← sum_div,← Nat.cast_sum]
  have eq : ∑ j : Start m s, weight m s j.val = volume m s :=
    (sum_subtype (ranks m s) (fun _ => Iff.rfl) (weight m s)).symm
  rw [eq,div_self pos.ne']

theorem single_rank (space : s + 2*edge m ≤ m) (q : ℕ) (qh : q ≤ s) (l : ℕ) :
    ∑ j : Start m s, (if j.val+q = l then pr j else 0) ≤
      (m.choose l:ℝ) / volume m s := by
  by_cases ex : ∃ j : Start m s, j.val+q = l
  · obtain ⟨j,rfl⟩ := ex
    rw [sum_eq_single_of_mem j (mem_univ _),if_pos rfl]
    · have lim := (mem_Icc.mp j.property).2
      have b : weight m s j.val ≤ m.choose (j.val+q) :=
        Route.choose_min (by omega) (by omega) (by omega)
      exact div_le_div_of_nonneg_right (by exact_mod_cast b) (by positivity)
    intro i _ ne
    apply if_neg
    exact fun e => ne (Subtype.ext (Nat.add_right_cancel e))
  · rw [sum_eq_zero (fun i _ => if_neg (fun e => ex ⟨i,e⟩))]
    positivity

theorem point_cost (space : s + 2*edge m ≤ m) (q : ℕ) (qh : q ≤ s)
    (l : ℕ) (p : Prop) [Decidable p] :
    ∑ j : Start m s, pr j * (if p ∧ j.val+q = l then (1:ℝ) else 0) ≤
    (if p then (1:ℝ) else 0) * ((m.choose l:ℝ) / volume m s) := by
  by_cases e : p
  · simpa [e,mul_ite] using single_rank space q qh l
  simp [e]

variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I]
    {A : Set P} (idx : A → I) {g : P → Cube r}
    {w : I → (P → Cube r) → ℝ} {L : ℝ}

def joint (w : I → (P → Cube r) → ℝ) (i : I) (a : Choice P r m s) : ℝ :=
  w i a.1 * pr a.2

omit [PartialOrder P] [Fintype I] in
theorem joint_prob (space : s + 2*edge m ≤ m) (hw : Stochastic w) :
    Stochastic (joint (m:=m) (s:=s) w) := by
  constructor
  · exact fun i a => mul_nonneg (hw.1 i _) (by unfold pr;positivity)
  · intro i
    simp only [Fintype.sum_prod_type,joint,← mul_sum,pr_total space,mul_one,hw.2]

def useCell (q : A → ℕ) (i : I) (a : Choice P r m s) (y : Cell r m) : ℝ :=
  ∑ x : A, if (idx x = i ∧ a.1 x.val = y.1) ∧ a.2.val + q x = y.2.val then 1 else 0

omit [PartialOrder P] [Fintype I] in
theorem use_mass (space : s + 2*edge m ≤ m)
    {q : A → ℕ} (qh : ∀ x, q x ≤ s) (i : I) (a : Choice P r m s) :
    ∑ y, useCell idx q i a y = ((univ.filter fun x => idx x = i).card:ℝ) := by
  unfold useCell
  rw [sum_comm]
  have one (x : A) :
      ∑ y : Cell r m, (if (idx x = i ∧ a.1 x.val = y.1) ∧ a.2.val + q x = y.2.val
        then (1:ℝ) else 0) = if idx x = i then 1 else 0 := by
    have le := (ok_range a.2 space (q x) (qh x)).2
    let j : Fin (m+1) := ⟨a.2.val + q x,by omega⟩
    rw [sum_eq_single_of_mem (a.1 x.val,j) (mem_univ _)]
    · simp [j]
    · rintro ⟨v,l⟩ _ ne
      apply if_neg
      exact fun e => ne (Prod.ext e.1.2.symm (Fin.ext e.2.symm))
  simp only [one,sum_boole]

omit [PartialOrder P] [Fintype I] in
theorem per_option (space : s + 2*edge m ≤ m)
    {q : A → ℕ} (qh : ∀ x, q x ≤ s) (i : I) (f : P → Cube r) (y : Cell r m) :
    ∑ j : Start m s, pr j * useCell idx q i (f,j) y ≤
      demand idx i f y.1 * ((m.choose y.2.val:ℝ) / volume m s) := by
  unfold useCell demand
  simp only [mul_sum,← sum_boole]
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro x _
  exact point_cost space _ (qh x) y.2.val (idx x = i ∧ f x.val = y.1)

theorem mean (space : s + 2*edge m ≤ m)
    {q : A → ℕ} (qh : ∀ x, q x ≤ s) (hf : Feasible idx g w L) (y : Cell r m) :
    Blocks.load (useCell idx q) (joint (s:=s) w) y ≤
      L*((m.choose y.2.val:ℝ)/volume m s) := by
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
theorem count_cells (q : A → ℕ) (d : I → Choice P r m s) (y : Cell r m) :
    ∑ i, useCell idx q i (d i) y =
      ((univ.filter fun x => (d (idx x)).1 x.val = y.1 ∧
        (d (idx x)).2.val + q x = y.2.val).card : ℝ) := by
  unfold useCell
  rw [sum_comm]
  have e (x : A) : (∑ i, if (idx x = i ∧ (d i).1 x.val = y.1) ∧
      (d i).2.val + q x = y.2.val then (1:ℝ) else 0) =
      if (d (idx x)).1 x.val = y.1 ∧ (d (idx x)).2.val + q x = y.2.val then 1 else 0 := by
    rw [sum_eq_single_of_mem (idx x) (mem_univ _)]
    · simp
    · exact fun i _ ne => if_neg (fun eq => ne eq.1.1.symm)
  simp only [e,sum_boole]

def requests {X : Type} [Fintype X] (v : X → Cube r) (l : X → ℕ)
    (u : Cube r) (j : ℕ) := univ.filter fun x => v x = u ∧ l x = j

theorem assign (hd : Decomposition idx h) (hf : Feasible idx g w L)
    (space : s + 2*edge m ≤ m) (q : A → ℕ) (qh : ∀ x, q x ≤ s) :
    ∃ (f : I → P → Cube r) (l : A → ℕ),
      (∀ i, Monotone (f i) ∧ ∀ z, z ∉ A → f i z = g z) ∧
      (∀ x, edge m ≤ l x ∧ l x + edge m ≤ m) ∧
      (∀ x y, idx x = idx y → l x + q y = l y + q x) ∧
      ∀ u j, j ≤ m → ((requests (fun x => f (idx x) x.val) l u j).card:ℝ) ≤
        L*((m.choose j:ℝ)/volume m s) + h := by
  have mass (i : I) (a : Choice P r m s) : ∑ y, useCell idx q i a y ≤ (h:ℝ) := by
    rw [use_mass idx space qh]
    exact_mod_cast hd.small i
  obtain ⟨d,pos,bd⟩ := Blocks.float (useCell idx q) (h:ℝ) (Nat.cast_nonneg _)
    (by intro i j v;unfold useCell;apply sum_nonneg;intros;split <;> norm_num)
    mass _ (joint_prob space hf.prob)
  let f i := (d i).1
  let l x := (d (idx x)).2.val + q x
  refine ⟨f,l,?_,fun x => ok_range (d (idx x)).2 space _ (qh x),?_,?_⟩
  · intro i
    have p := pos i
    unfold joint at p
    have pw : 0 < w i (d i).1 := lt_of_le_of_ne (hf.prob.1 _ _)
      (fun e => by rw [← e,zero_mul] at p;exact lt_irrefl _ p)
    exact hf.valid _ _ pw
  · intro x y e
    unfold l
    rw [e]
    omega
  · intro u j jm
    let y : Cell r m := (u,⟨j,Nat.lt_succ_of_le jm⟩)
    have b := bd y
    rw [count_cells] at b
    exact b.trans (add_le_add_right (mean idx space qh hf y) _)

theorem margin (hm : 8 ≤ m) (space : s + 2*edge m ≤ m)
    (ht : t ≤ edge m) (hb : 100*h*m^3 ≤ 2^t)
    (left : edge m ≤ k) (right : k + edge m ≤ m)
    (cap : L ≤ (1-3/(m:ℝ))*volume m s) :
    L*((m.choose k:ℝ) / volume m s) + h ≤ (1-2/(m:ℝ))*m.choose k := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have z : 2^t ≤ m.choose k := by
    apply (size_lower t).trans
    apply (Nat.choose_le_choose t (show 2*t ≤ m by omega)).trans
    exact Route.choose_middle (by omega) (by omega)
  have u : h*m ≤ m.choose k := calc
    _ ≤ 100*h * m^3 := Nat.mul_le_mul (by omega)
      (by simpa using Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 1 ≤ 3))
    _ ≤ _ := hb.trans z
  have ub : (h:ℝ) ≤ (m.choose k:ℝ)/m :=
    (le_div_iff₀ hp).mpr (by exact_mod_cast u)
  have vp : 0 < (volume m s:ℝ) := Nat.cast_pos.mpr (vol_pos space)
  apply (add_le_add (mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ (m.choose k:ℝ)/volume m s)) ub).trans
  apply le_of_eq
  field_simp
  ring

end
end HeightRounding
