import Prob13Matching

/-! One-step test coefficients for a schedule of prefix and rank requests.
Each component owns at most one request in each rank. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Step13
open Route (step den nonneg step_total bridge)
set_option maxHeartbeats 1400000

theorem bounds {X Y : Cube m} (hm : Big m) (gap : X.card + 13 ≤ k)
    (tail : k+m/4 ≤ m) (h : step X k Y ≠ 0) :
    1/(2:ℝ)^m ≤ step X k Y ∧ step X k Y ≤ 1/D m := by
  have big := hm.1
  unfold step at *
  split
  · have hi : D m ≤ den m X.card k :=
      hm.huge (k:=k-X.card) (n:=m-X.card) (by omega) (by omega)
    have up : den m X.card k ≤ (2:ℝ)^m := by
      unfold den
      exact_mod_cast (Nat.choose_le_choose (k-X.card) (Nat.sub_le m X.card)).trans
        (Nat.choose_le_two_pow _ _ (by omega)).le
    have p : 0 < D m := (config m hm).Dp
    exact ⟨one_div_le_one_div_of_le (p.trans_le hi) up,one_div_le_one_div_of_le p hi⟩
  · split at h <;> contradiction

abbrev Label (r m : ℕ) := Cube r × Cube m

structure Plan (I : Type) (r m : ℕ) where
  uses : I → ℕ → Prop
  tag : I → ℕ → Cube r
  range : ∀ i k, uses i k → 13 ≤ k ∧ k + m/4 ≤ m
  apart : ∀ i k j, uses i k → uses i j → k < j → k+13 ≤ j

variable {I : Type} [Fintype I] {r m k : ℕ}
namespace Plan
variable (P : Plan I r m)

abbrev Now (k : ℕ) := {i // P.uses i k}
def ask (i : I) (t : Label r m) : Prop :=
  P.uses i t.2.card ∧ P.tag i t.2.card = t.1

def bill (S : Cube m) (i : I) (t : Label r m) : ℝ :=
  if P.ask i t then step S t.2.card t.2 else 0

def load (s : I → Cube m) (t : Label r m) : ℝ :=
  ∑ i, P.bill (s i) i t

def From (s : I → Cube m) (k : ℕ) : Prop :=
  ∀ i j, k ≤ j → P.uses i j → (s i).card + 13 ≤ j

def x (s : I → Cube m) (k : ℕ) (i : P.Now k) (y : Label r m) : ℝ :=
  if P.tag i.val k = y.1 then step (s i.val) k y.2 else 0

def c (k : ℕ) (t : Label r m) (i : P.Now k) (y : Label r m) : ℝ :=
  if y.2.card = k ∧ k < t.2.card then P.bill y.2 i.val t else 0

omit [Fintype I] in
theorem bill_pos (S : Cube m) (i : I) (t : Label r m) : 0 ≤ P.bill S i t := by
  unfold bill
  split
  · exact nonneg _ _ _
  · exact le_rfl

omit [Fintype I] in
theorem x_data {s : I → Cube m} (i : P.Now k) {y : Label r m} (pos : P.x s k i y ≠ 0) :
    P.tag i.val k = y.1 ∧ s i.val ⊆ y.2 ∧ y.2.card = k := by
  unfold x step at pos
  split at pos
  · rename_i e
    split at pos
    · exact ⟨e,by assumption⟩
    contradiction
  contradiction

omit [Fintype I] in
theorem x_bounds {s : I → Cube m} (hm : Big m) (fr : P.From s k)
    (i : P.Now k) (y : Label r m) :
    P.x s k i y = 0 ∨ (1/(2:ℝ)^m ≤ P.x s k i y ∧ P.x s k i y ≤ 1/D m) := by
  by_cases e : P.x s k i y = 0
  · exact Or.inl e
  right
  have key := (P.x_data _ e).1
  rw [x,if_pos key] at e ⊢
  exact bounds hm (fr _ _ le_rfl i.property) (P.range _ _ i.property).2 e

omit [Fintype I] in
theorem c_bounds (hm : Big m) (t : Label r m) (i : P.Now k) (y : Label r m) :
    P.c k t i y = 0 ∨ (1/(2:ℝ)^m ≤ P.c k t i y ∧ P.c k t i y ≤ 1/D m) := by
  by_cases e : P.c k t i y = 0
  · exact Or.inl e
  right
  unfold c bill at e ⊢
  split at e
  · rename_i h
    rw [if_pos h]
    split at e
    · rename_i ask
      rw [if_pos ask]
      have gap := P.apart _ _ _ i.property ask.1 h.2
      exact bounds hm (by rw [h.1];exact gap) (P.range _ _ ask.1).2 e
    contradiction
  contradiction

omit [Fintype I] in
theorem c_size (i : P.Now k) (y : Label r m) :
    (univ.filter fun t => P.c k t i y ≠ 0).card ≤ 2^(2*m) := by
  let f (s : Cube m) : Label r m := (P.tag i.val s.card,s)
  have sub : (univ.filter fun t => P.c k t i y ≠ 0) ⊆ univ.image f := by
    intro t ht
    have nz := (mem_filter.mp ht).2
    have ask : P.ask i.val t := by
      by_contra e
      simp [c,bill,e] at nz
    exact mem_image.mpr ⟨t.2,mem_univ _,Prod.ext ask.2 rfl⟩
  apply (card_le_card sub).trans
  apply card_image_le.trans
  simpa only [card_univ,Fintype.card_finset,Fintype.card_fin] using
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ 2*m by omega))

omit [Fintype I] in
theorem x_left {s : I → Cube m} (fr : P.From s k) (i : P.Now k) :
    ∑ y, P.x s k i y = 1 := by
  have gap := fr _ _ le_rfl i.property
  have h := (P.range _ _ i.property).2
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [x,sum_ite_eq,mem_univ,ite_true]
  exact step_total _ (by omega) (by omega)

theorem x_right {s : I → Cube m} (y : Label r m) :
    ∑ i, P.x s k i y ≤ P.load s y := by
  have a : ∀ i : P.Now k, P.x s k i y ≤ P.bill (s i.val) i.val y := by
    intro i
    by_cases e : P.x s k i y = 0
    · rw [e]; exact P.bill_pos _ _ _
    obtain ⟨key,_,rk⟩ := P.x_data _ e
    have ask : P.ask i.val y := by unfold ask;rw [rk];exact ⟨i.property,key⟩
    rw [x,bill,if_pos key,if_pos ask,rk]
  apply (sum_le_sum (s:=univ) (fun i _ => a i)).trans
  unfold load
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => P.uses i k)]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => P.bill_pos _ _ _))

omit [Fintype I] in
theorem expect {s : I → Cube m} (fr : P.From s k) (t : Label r m) (ht : k < t.2.card)
    (i : P.Now k) :
    ∑ y, P.x s k i y * P.c k t i y = P.bill (s i.val) i.val t := by
  by_cases ask : P.ask i.val t
  · rw [Fintype.sum_prod_type,sum_comm]
    simp only [x,c,bill,ask,ht,and_true,if_true,ite_mul,zero_mul,
      sum_ite_eq,mem_univ]
    have gap := fr _ _ le_rfl i.property
    rw [← bridge (s i.val) t.2 (show (s i.val).card ≤ k by omega) ht.le]
    apply sum_congr rfl
    intro Y _
    by_cases rank : Y.card = k
    · rw [if_pos rank]
    · simp [step,rank]
  · simp [c,bill,ask]

theorem c_total {s : I → Cube m} (hm : Big m) (fr : P.From s k)
    (inv : ∀ y : Label r m, k ≤ y.2.card → P.load s y ≤ 1 - 4*eps m)
    (t : Label r m) : ∑ i, ∑ y, P.x s k i y * P.c k t i y ≤ 1 := by
  have p := hm.eps_pos
  by_cases h : k < t.2.card
  · simp only [P.expect fr t h]
    apply le_trans _ ((inv t h.le).trans (sub_le_self _ (by positivity)))
    unfold load
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => P.uses i k)]
    exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => P.bill_pos _ _ _))
  · simp [c,h]

theorem column_bound {s : I → Cube m}
    (hm : Big m) (inv : ∀ y : Label r m, k ≤ y.2.card → P.load s y ≤ 1 - 4*eps m)
    (y : Label r m) : ∑ i, P.x s k i y ≤ 1 - 4*eps m := by
  by_cases h : k ≤ y.2.card
  · exact (P.x_right _).trans (inv _ h)
  have e (i : P.Now k) : P.x s k i y = 0 := by
    by_contra nz
    exact h (P.x_data i nz).2.2.ge
  simp only [e,sum_const_zero]
  linarith [hm.eps_small]

theorem source_size {s : I → Cube m} (hm : Big m) (fr : P.From s k)
    (inv : ∀ y : Label r m, k ≤ y.2.card → P.load s y ≤ 1 - 4*eps m) (v : Cube r) :
    (univ.filter (fun i : P.Now k => P.tag i.val k = v)).card ≤ 2^m := by
  have one (i : P.Now k) :
      (∑ Y : Cube m, P.x s k i (v,Y)) = if P.tag i.val k = v then 1 else 0 := by
    have z := fr _ _ le_rfl i.property
    have le := (P.range _ _ i.property).2
    by_cases e : P.tag i.val k = v
    · simp only [x,e,if_true]
      exact step_total _ (by omega) (by omega)
    · simp [x,e]
  have t := sum_le_sum (s:=univ) (fun (Y : Cube m) _ => P.column_bound hm inv (v,Y))
  rw [sum_comm] at t
  simp only [one,sum_boole,sum_const,nsmul_eq_mul,card_univ,Fintype.card_finset,
    Fintype.card_fin] at t
  have pp := hm.eps_pos
  have a := t.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
  exact_mod_cast a

theorem target_size (v : Cube r) : (univ.filter (fun y : Label r m => y.1 = v)).card ≤ 2^m := by
  let f (Y : Cube m) : Label r m := (v,Y)
  have inc : univ.filter (fun y : Label r m => y.1 = v) ⊆ univ.image f := by
    rintro ⟨z,Y⟩ h
    exact mem_image.mpr ⟨Y,mem_univ _,Prod.ext (mem_filter.mp h).2.symm rfl⟩
  simpa using (card_le_card inc).trans card_image_le

end Plan
end Step13
