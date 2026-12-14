import OrdCentral

/-!
# The three regions of the binomial table used for the sharp R3 example
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {t s i j : ℕ}

def left (t i : ℕ) := univ.filter (fun x : T t => x.level.val < i)
def right (t i : ℕ) := univ.filter (fun x : T t => i ≤ x.level.val)

theorem slots (p : ℕ → Prop) [DecidablePred p] (t : ℕ) :
    (univ.filter (fun x : T t => p x.level.val)).card =
      ∑ i : Fin (t+1), if p i.val then bin t i else 0 := by
  rw [card_filter,Fintype.sum_equiv (levels (bin t)) (fun x => if p x.level.val then 1 else 0)
    (fun x => if p x.1.val then 1 else 0) (fun _ => rfl),Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  by_cases l : p i.val <;> simp [l]

theorem left_sum (t i : ℕ) : (left t i).card =
    ∑ j : Fin (t+1), if j.val < i then bin t j else 0 := slots (fun j => j < i) _
theorem right_sum (t i : ℕ) : (right t i).card =
    ∑ j : Fin (t+1), if i ≤ j.val then bin t j else 0 := slots (fun j => i ≤ j) _

theorem regions_sum (t s : ℕ) : (left t (center t s)).card +
    (right t (center t s+s)).card + largest t s = 2^t := by
  unfold largest middleRanks
  rw [left_sum,right_sum,sum_filter,← sum_add_distrib,← sum_add_distrib,← bin_sum]
  apply sum_congr rfl
  intro i _
  split <;> split <;> split <;> omega

theorem left_grows (u : i ≤ t) : (left t i).card + 1 ≤ (left (t+1) (i+1)).card := by
  rw [left_sum,left_sum]
  have eq (n k : ℕ) :
      (∑ j : Fin (n+1), if j.val < k then bin n j else 0) =
      ∑ j ∈ range (n+1), if j < k then n.choose j else 0 :=
    Fin.sum_univ_eq_sum_range (fun j => if j < k then n.choose j else 0) _
  rw [eq,eq,sum_range_succ _ (t+1)]
  apply le_trans _ (Nat.le_add_right _ _)
  have e : 1 = ∑ j ∈ range (t+1), if j = i then 1 else 0 := by
    simp [show i < t+1 by omega]
  conv_lhs => rhs; rw [e]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  by_cases b : j = i
  · subst j
    simpa using (Nat.choose_pos (show i ≤ t+1 by omega))
  by_cases lt : j < i
  · rw [if_pos lt,if_neg b,if_pos (show j < i+1 by omega)]
    exact Nat.choose_le_succ _ _
  rw [if_neg lt,if_neg b]
  exact Nat.zero_le _

theorem right_grows (u : i ≤ t+1) : (right t i).card + 1 ≤ (right (t+1) i).card := by
  rw [right_sum,right_sum]
  have eq (n k : ℕ) :
      (∑ j : Fin (n+1), if k ≤ j.val then bin n j else 0) =
      ∑ j ∈ range (n+1), if k ≤ j then n.choose j else 0 :=
    Fin.sum_univ_eq_sum_range (fun j => if k ≤ j then n.choose j else 0) _
  rw [eq,eq,sum_range_succ _ (t+1),if_pos u,Nat.choose_self]
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro j _
  split
  · exact Nat.choose_le_succ _ _
  exact le_rfl

def critical (s a b : ℕ) (j : Fin (s+1)) :=
  1 + (if j = 0 then a else 0) + (if j = Fin.last s then b else 0)

theorem critical_pos (s a b : ℕ) (j : Fin (s+1)) : 0 < critical s a b j := by
  unfold critical; omega

theorem critical_sum (s a b : ℕ) : (∑ j, critical s a b j) = s+1+a+b := by
  simp [critical,sum_add_distrib]

theorem critical_lo (p : 0 < s) (a b : ℕ) : critical s a b 0 = a+1 := by
  have ne : (0 : Fin (s+1)) ≠ Fin.last s := fun e => p.ne' (congrArg Fin.val e.symm)
  simp [critical,ne,Nat.add_comm]

theorem critical_hi (p : 0 < s) (a b : ℕ) : critical s a b (Fin.last s) = b+1 := by
  have ne : (Fin.last s) ≠ 0 := fun e => p.ne' (congrArg Fin.val e)
  simp [critical,ne,Nat.add_comm]

end
end OrdRanks
