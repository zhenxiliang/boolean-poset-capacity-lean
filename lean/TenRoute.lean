import TenSweep
import ProbMatching

open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Route
set_option maxHeartbeats 1500000
variable {I X : Type} [Fintype I] [Fintype X] {r m k : ℕ}

theorem Plan.pick (P : Plan I r m) (hm : 2^30 ≤ m)
    (k : ℕ) (s : I → Cube m) (fr : P.From s k)
    (inv : ∀ y : Label r m, k ≤ y.2.card → P.load s y ≤ 1-4/(m:ℝ)^2) :
    ∃ f, P.Matched s k f := by
  obtain ⟨f,inj,pos,drift⟩ := TestRounding.matching (m:=m) (by omega)
    (fun i : P.Now k => P.tag i.val k) (fun y : Label r m => y.1)
    (P.x s k) (P.c k) (by
      intro v
      convert P.source_size hm fr inv v using 3) (by
      intro v
      convert Plan.target_size (m:=m) v using 3)
    (fun i _ e => (P.x_data i e).1) (P.x_bounds hm fr) (P.x_left fr)
    (P.column_bound hm inv) (P.c_bounds hm) (P.c_size) (P.c_total fr inv)
  exact ⟨f,inj,pos,drift⟩

theorem Plan.initial (P : Plan I r m) (hm : 2^30 ≤ m)
    (size : ∀ t : Label r m, ((univ.filter fun i => P.ask i t).card:ℝ) ≤
      (1-11/(m:ℝ))*m.choose t.2.card) :
    ∃ z, P.Future (fun _ => ∅) 0 z := by
  have fr : P.From (fun _ => ∅) 0 := by
    intro i j _ h
    simpa using (P.range i j h).1
  apply P.sweep hm (P.pick hm) fr
  intro t _
  have le : t.2.card ≤ m := by simpa using card_le_univ t.2
  have cp : 0 < (m.choose t.2.card:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos le)
  simp only [load,bill,step,empty_subset,and_self,if_true,den,card_empty,
    Nat.sub_zero,← sum_filter,sum_const,nsmul_eq_mul,budget,Nat.cast_zero,
    zero_mul,add_zero,mul_one_div]
  exact (div_le_iff₀ cp).mpr (size t)

structure Schedule (idx : X → I) (v : X → Cube r) (t : X → ℕ) (m : ℕ) : Prop where
  range : ∀ x, 30 ≤ t x ∧ t x + m/4 ≤ m
  unique : ∀ x y, idx x = idx y → t x = t y → x = y
  gap : ∀ x y, idx x = idx y → t x < t y → t x + 30 ≤ t y
  size : ∀ (u : Cube r) (k : ℕ), k ≤ m →
    ((univ.filter fun x => v x = u ∧ t x = k).card:ℝ) ≤ (1-11/(m:ℝ))*m.choose k

namespace Schedule
variable {idx : X → I} {v : X → Cube r} {t : X → ℕ} (w : Schedule idx v t m)

def request (idx : X → I) (t : X → ℕ) (i : I) (k : ℕ) := ∃ x, idx x = i ∧ t x = k

def pref (idx : X → I) (v : X → Cube r) (t : X → ℕ) (i : I) (k : ℕ) : Cube r :=
  if h : request idx t i k then v (Classical.choose h) else ∅

def plan (w : Schedule idx v t m) : Plan I r m where
  uses := request idx t
  tag := pref idx v t
  range := by
    rintro i k ⟨x,_,rfl⟩
    exact w.range _
  apart := by
    rintro i k j ⟨x,xi,rfl⟩ ⟨y,yi,rfl⟩
    exact w.gap _ _ (xi.trans yi.symm)

omit [Fintype I] in
theorem tag_eq (x : X) : w.plan.tag (idx x) (t x) = v x := by
  have e : request idx t (idx x) (t x) := ⟨x,rfl,rfl⟩
  change pref idx v t (idx x) (t x) = _
  rw [pref,dif_pos e]
  exact congrArg v (w.unique _ _ (Classical.choose_spec e).1 (Classical.choose_spec e).2)

theorem plan_size (y : Label r m) :
    ((univ.filter fun i => w.plan.ask i y).card:ℝ) ≤ (1-11/(m:ℝ))*m.choose y.2.card := by
  have inc : univ.filter (fun i => w.plan.ask i y) ⊆
      (univ.filter (fun x => v x = y.1 ∧ t x = y.2.card)).image idx := by
    intro i hi
    obtain ⟨⟨x,xi,xt⟩,p⟩ := (mem_filter.mp hi).2
    rw [← xi,← xt,w.tag_eq] at p
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,p,xt⟩,xi⟩
  exact (Nat.cast_le.mpr ((card_le_card inc).trans card_image_le)).trans
    (w.size _ _ (by simpa using card_le_univ y.2))

include w in
theorem route (hm : 2^30 ≤ m) :
    ∃ z : X → Cube m, (∀ x, (z x).card = t x) ∧
      (∀ x y, idx x = idx y → t x < t y → z x ⊆ z y) ∧
      (∀ x y, v x = v y → z x = z y → x = y) := by
  obtain ⟨f,ok⟩ := w.plan.initial hm w.plan_size
  have req (x : X) : w.plan.uses (idx x) (t x) := ⟨x,rfl,rfl⟩
  let z x := f (idx x) (t x)
  have rk (x : X) : (z x).card = t x := ok.rank _ _ (Nat.zero_le _) (req x)
  refine ⟨z,rk,?_,?_⟩
  · intro x y e le
    unfold z
    rw [e]
    have q := req x
    rw [e] at q
    exact ok.chain _ _ _ (Nat.zero_le _) le q (req y)
  · intro x y e eq
    have q : t x = t y := (rk x).symm.trans ((congrArg card eq).trans (rk y))
    refine w.unique x y ?_ q
    apply ok.separate _ _ (t y) (Nat.zero_le _) _ (req y)
    · simpa only [q] using (w.tag_eq x).trans (e.trans (w.tag_eq y).symm)
    · unfold z at eq
      rwa [q] at eq
    · rw [← q];exact req x

end Schedule
end Route
