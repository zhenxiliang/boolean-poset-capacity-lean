import LongLP
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Rectangles with prescribed terminal lengths
GPT、甄喜亮、胡涵

Use vertical initial segments and horizontal middle segments. At the
right end the remaining rows are kept in order. Each row advances by
the number of deletions on each side, giving explicit coordinates.
-/
namespace LongChains.Rectangle
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {A B : ℕ} (π : Equiv.Perm (Fin B))

def left (j : Fin B) (r : ℕ) := ((Iio j).filter fun i => (π i).val < r).card
def right (j : Fin B) (r : ℕ) := ((Ioi j).filter fun i => (π i).val < r).card

theorem sides (j : Fin B) (r : ℕ) (ok : r ≤ (π j).val) :
    left π j r + right π j r = r := by
  let l := (Iio j).filter fun i => (π i).val < r
  let u := (Ioi j).filter fun i => (π i).val < r
  have dis : Disjoint l u := by
    apply disjoint_left.mpr
    intro i hl hu
    exact not_lt_of_ge (mem_Iio.mp (mem_filter.mp hl).1).le (mem_Ioi.mp (mem_filter.mp hu).1)
  let v : Fin B := ⟨r,ok.trans_lt (π j).isLt⟩
  have eq : (l ∪ u).card = (Iio v).card := by
    apply card_equiv π
    intro i
    simp only [l,u,mem_union,mem_filter,mem_Iio,mem_Ioi]
    change (_ ∨ _) ↔ (π i).val < r
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h]
    · simp [not_lt_of_ge ok]
    · simp [h]
  rw [card_union_of_disjoint dis,Fin.card_Iio] at eq
  exact eq

theorem order (j i : Fin B) (r : ℕ) (ok : r ≤ (π j).val) (lt : j < i) :
    j.val + left π i r < i.val + left π j r := by
  let p := fun a => (π a).val < r
  have inc := filter_subset_filter (fun a => ¬ p a) (Iio_subset_Iio lt.le)
  have strict := (ssubset_iff_of_subset inc).mpr
    ⟨j,mem_filter.mpr ⟨mem_Iio.mpr lt,not_lt_of_ge ok⟩,by simp⟩
  have l := card_lt_card strict
  have a := filter_card_add_filter_neg_card_eq_card (s:=Iio j) p
  have b := filter_card_add_filter_neg_card_eq_card (s:=Iio i) p
  rw [Fin.card_Iio] at a b
  change j.val + ((Iio i).filter p).card < i.val + ((Iio j).filter p).card
  omega

def length (A : ℕ) (j : Fin B) := A-B+1+j.val+(π j).val
def step (A : ℕ) (j : Fin B) (t : ℕ) := t-j.val-(A-B)

def point (A : ℕ) (j : Fin B) (t : ℕ) : ℕ × ℕ :=
  (B-1-j.val + min (t-j.val) (A-B) + left π j (step A j t),
   min t j.val + right π j (step A j t))

theorem valid (ab : B ≤ A) (j : Fin B) (t : ℕ) (ht : t < length π A j) :
    (point π A j t).1 < A ∧ (point π A j t).2 < B ∧
    (point π A j t).1 + (point π A j t).2 = B-1-j.val+t := by
  unfold length at ht
  have active : step A j t ≤ (π j).val := by unfold step; omega
  have x := sides π j _ active
  have l : left π j (step A j t) ≤ j.val := by
    unfold left
    apply (card_filter_le _ _).trans
    rw [Fin.card_Iio]
  have u : right π j (step A j t) ≤ B-1-j.val := by
    unfold right
    apply (card_filter_le _ _).trans
    rw [Fin.card_Ioi]
  dsimp [point]
  unfold step at *
  omega

theorem mono (A : ℕ) (j : Fin B) (t u : ℕ) (le : t ≤ u) :
    (point π A j t).1 ≤ (point π A j u).1 ∧ (point π A j t).2 ≤ (point π A j u).2 := by
  have lt : step A j t ≤ step A j u := by unfold step; omega
  have m (s : Finset (Fin B)) :
      (s.filter fun i => (π i).val < step A j t).card ≤
      (s.filter fun i => (π i).val < step A j u).card := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,((mem_filter.mp hi).2).trans_le lt⟩
  dsimp [point,left,right]
  exact ⟨Nat.add_le_add (by omega) (m _),Nat.add_le_add (by omega) (m _)⟩

theorem unique (ab : B ≤ A) (j i : Fin B) (t u : ℕ)
    (ht : t < length π A j) (hu : u < length π A i)
    (e : point π A j t = point π A i u) : j = i ∧ t = u := by
  have x := (valid π ab j t ht).2.2
  rw [e,(valid π ab i u hu).2.2] at x
  have r : step A j t = step A i u := by unfold step; omega
  have s : t-j.val = u-i.val := by omega
  have eq := congrArg Prod.fst e
  dsimp only [point] at eq
  rw [s,r] at eq
  unfold length at ht hu
  have l : step A i u ≤ (π j).val := by rw [←r]; unfold step; omega
  have w : step A i u ≤ (π i).val := by unfold step; omega
  rcases lt_trichotomy j i with h|rfl|h
  · have := order π _ _ _ l h; omega
  · exact ⟨rfl,by omega⟩
  · have := order π _ _ _ w h; omega

theorem size (ab : B ≤ A) : ∑ j, length π A j = A*B := by
  have idSum : (∑ j : Fin B, j.val)*2 = B*(B-1) := by
    rw [sum_fin_eq_sum_range,←sum_range_id_mul_two]
    congr 1
    apply sum_congr rfl
    intro j hj
    simp [mem_range.mp hj]
  simp only [length,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [Equiv.sum_comp π Fin.val]
  by_cases h : B = 0
  · subst B; simp
  have e : A-B+B = A := Nat.sub_add_cancel ab
  have f : B-1+1=B := by omega
  nlinarith only [idSum,congrArg (fun x => B*x) e,congrArg (fun x => B*x) f]

abbrev Slot (A : ℕ) := Σ j : Fin B, Fin (length π A j)

/-- The rectangle decomposition of (4) for every permutation. -/
theorem rectangle (ab : B ≤ A) :
    ∃ e : Slot π A ≃ Fin A × Fin B, ∀ j (t : Fin (length π A j)),
      ((e ⟨j,t⟩).1.val,(e ⟨j,t⟩).2.val) = point π A j t.val := by
  let f : Slot π A → Fin A × Fin B := fun x =>
    (⟨(point π A x.1 x.2).1,(valid π ab _ _ x.2.isLt).1⟩,
     ⟨(point π A x.1 x.2).2,(valid π ab _ _ x.2.isLt).2.1⟩)
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨i,t⟩ ⟨j,u⟩ e
      have e' := congrArg (fun v : Fin A × Fin B => (v.1.val,v.2.val)) e
      obtain ⟨rfl,h⟩ := unique π ab i j _ _ t.isLt u.isLt e'
      exact congrArg (Sigma.mk i) (Fin.ext h)
    · simp [Slot,Fintype.card_sigma,size π ab]
  exact ⟨Equiv.ofBijective f bij, fun _ _ => rfl⟩

#print axioms rectangle
#print axioms mono
end
end LongChains.Rectangle
