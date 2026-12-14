import OrdJoint

/-!
# Exact two-state dynamic program for the oriented path
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
variable {h n : ℕ}

abbrev bits (x : ℕ) := Nat.clog 2 x
abbrev State := ℕ × ℕ

def step (s : State) (x : ℕ) : State :=
  (min (s.2 + bits x) (s.1 + bits (x+1)),
    min (s.2 + bits (x+1)) (s.1 + bits (x+2)))

def run (a : ℕ → ℕ) : ℕ → State
  | 0 => (0,0)
  | k+1 => step (run a k) (a k)

def phase (s : State) (r : ℕ) := if r = 0 then s.1 else s.2

noncomputable section
def walk (a : ℕ → ℕ) (o : Orientation) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, r =>
    if 0 < k ∧ o (k-1) then walk a o k 0 + bits (a k + 1 + r)
    else walk a o k 1 + bits (a k + r)

theorem walk_sum (a : ℕ → ℕ) (o : Orientation) (k r : ℕ) :
    walk a o k r = ∑ i ∈ range k, bits (a i +
      ((if 0 < i ∧ o (i-1) then 1 else 0) +
      (if i+1 < k then (if o i then 0 else 1) else r))) := by
  induction k generalizing r with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk,sum_range_succ]
    by_cases he : 0 < k ∧ o (k-1)
    · rw [if_pos he,ih,if_pos he,if_neg (lt_irrefl _),Nat.add_assoc]
      congr 1
      apply sum_congr rfl
      intro i hi
      have l := mem_range.mp hi
      have e : (if i+1 < k then (if o i then 0 else 1) else 0) =
          (if i+1 < k+1 then (if o i then 0 else 1) else 0) := by
        rw [if_pos (show i+1 < k+1 by omega)]
        by_cases t : i+1 < k
        · rw [if_pos t]
        have q : o i := (show k-1 = i by omega) ▸ he.2
        rw [if_neg t,if_pos q]
      rw [if_pos (show i+1 < k+1 by omega),e,if_pos (show i+1 < k+1 by omega)]
    rw [if_neg he,ih,if_neg he,if_neg (lt_irrefl _),zero_add]
    congr 1
    apply sum_congr rfl
    intro i hi
    have l := mem_range.mp hi
    rw [if_pos (show i+1 < k+1 by omega)]
    by_cases t : i+1 < k
    · rw [if_pos t]
    have q : ¬ o i := fun p => he ⟨by omega,(show i = k-1 by omega) ▸ p⟩
    rw [if_neg t,if_neg q]

theorem walk_cost (a : ℕ → ℕ) (o : Orientation) (h : ℕ) :
    walk a o h 0 = cost (fun i : Fin h => a i) o := by
  rw [walk_sum,← Fin.sum_univ_eq_sum_range]
  unfold cost
  apply sum_congr rfl
  intro i _
  unfold width indeg L R
  by_cases e : i.val+1 < h <;> by_cases q : o i.val <;>
    by_cases b : 0 < i.val ∧ o (i.val-1) <;> simp [e,q,b,bits]

theorem last_edge (a : ℕ → ℕ) (o : Orientation) (k r : ℕ) (v : Prop) :
    walk a (fun i => if i+1 = k then v else o i) k r = walk a o k r := by
  rw [walk_sum,walk_sum]
  apply sum_congr rfl
  intro i hi
  have l := mem_range.mp hi
  have e : (0 < i ∧ (if i-1+1 = k then v else o (i-1))) ↔ (0 < i ∧ o (i-1)) := by
    by_cases p : 0 < i
    · rw [if_neg (show i-1+1 ≠ k by omega)]
    simp [p]
  by_cases b : i+1 < k
  · simp only [e,if_pos b,if_neg b.ne]
  simp only [e,if_neg b]

theorem step_phase (s : State) (x : ℕ) (r : ℕ) (hr : r ≤ 1) :
    phase (step s x) r = min (phase s 1 + bits (x+r)) (phase s 0 + bits (x+1+r)) := by
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl <;> rfl

theorem run_optimal (a : ℕ → ℕ) (k r : ℕ) (hr : r ≤ 1) :
    IsLeast {c | ∃ o, walk a o k r = c} (phase (run a k) r) := by
  induction k generalizing r with
  | zero => simp [run,phase,walk,IsLeast,lowerBounds]
  | succ k ih =>
    rw [run,step_phase _ _ r hr]
    have h0 := ih 0 (by decide)
    have h1 := ih 1 (by decide)
    constructor
    · obtain ⟨v,hv⟩ := h1.1
      obtain ⟨w,hw⟩ := h0.1
      by_cases e : phase (run a k) 1 + bits (a k+r) ≤ phase (run a k) 0 + bits (a k+1+r)
      · refine ⟨fun i => if i+1 = k then False else v i,?_⟩
        have t : ¬ (0 < k ∧ (if k-1+1 = k then False else v (k-1))) := by
          rintro ⟨p,z⟩
          rwa [if_pos (by omega : k-1+1=k)] at z
        rw [walk,if_neg t,last_edge,hv,min_eq_left e]
      have p : 0 < k := by
        by_contra! p
        have eq : k = 0 := by omega
        subst k
        exact e (Nat.add_le_add_left (Nat.clog_mono_right _ (by omega)) _)
      refine ⟨fun i => if i+1 = k then True else w i,?_⟩
      have t : 0 < k ∧ (if k-1+1 = k then True else w (k-1)) :=
        ⟨p,by rw [if_pos (by omega : k-1+1=k)]; trivial⟩
      rw [walk,if_pos t,last_edge,hw,min_eq_right (by omega)]
    · rintro _ ⟨o,rfl⟩
      rw [walk]
      split
      · exact (min_le_right _ _).trans (Nat.add_le_add_right (h0.2 ⟨o,rfl⟩) _)
      exact (min_le_left _ _).trans (Nat.add_le_add_right (h1.2 ⟨o,rfl⟩) _)

/-- The recurrence evaluates the minimum over all orientations. -/
theorem D_run (a : ℕ → ℕ) (h : ℕ) : D (fun i : Fin h => a i) = (run a h).1 := by
  have opt := run_optimal a h 0 (by decide)
  obtain ⟨o,h₁⟩ := opt.1
  rw [walk_cost] at h₁
  refine le_antisymm ((D_le _ o).trans_eq h₁) ?_
  obtain ⟨o,h₂⟩ := D_spec (fun i : Fin h => a i)
  exact opt.2 ⟨o,(walk_cost a o h).trans h₂⟩

end
end OrdRanks
