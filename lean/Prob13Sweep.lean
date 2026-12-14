import Prob13Layer

/-! Sequential lifting. Only labels strictly above the current layer enter
the conditional-load invariant. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Step13
set_option maxHeartbeats 1450000
variable {I : Type} [Fintype I] {r m k : ℕ}

def budget (m k : ℕ) : ℝ := 1 - 11*loss m + k * (7*eps m)

theorem budget_step (m k : ℕ) : budget m (k+1) = budget m k + 7*eps m := by
  unfold budget
  push_cast
  ring

theorem budget_le (hm : Big m) (km : k ≤ m) : budget m k ≤ 1 - 4*eps m := by
  have kn : (k:ℝ) ≤ m := by exact_mod_cast km
  have one : (1:ℝ) ≤ m := by have := hm.1;exact_mod_cast (show 1 ≤ m by omega)
  unfold budget
  linarith only [mul_le_mul_of_nonneg_right kn hm.eps_pos.le,
    mul_le_mul_of_nonneg_right one hm.eps_pos.le,hm.loss_mul]

namespace Plan
variable (P : Plan I r m)

structure Matched (s : I → Cube m) (k : ℕ) (f : P.Now k → Label r m) : Prop where
  inj : Function.Injective f
  edge : ∀ i, 0 < P.x s k i (f i)
  drift : ∀ t, ∑ i, P.c k t i (f i) ≤ (∑ i, ∑ y, P.x s k i y * P.c k t i y) + 7*eps m

def update (s : I → Cube m) (k : ℕ) (f : P.Now k → Label r m) (i : I) :=
  if h : P.uses i k then (f ⟨i,h⟩).2 else s i

variable {P} {s : I → Cube m} {f : P.Now k → Label r m}

theorem current (mat : P.Matched s k f) (i : I) (hi : P.uses i k) :
    s i ⊆ P.update s k f i ∧ (P.update s k f i).card = k := by
  rw [update,dif_pos hi]
  exact (P.x_data _ (mat.edge ⟨i,hi⟩).ne').2

theorem update_from (mat : P.Matched s k f) (fr : P.From s k) :
    P.From (P.update s k f) (k+1) := by
  intro i j kj hj
  by_cases e : P.uses i k
  · rw [(current mat i e).2]
    exact P.apart _ _ _ e hj kj
  · rw [update,dif_neg e]
    exact fr i j (by omega) hj

theorem update_load (mat : P.Matched s k f) (fr : P.From s k)
    (t : Label r m) (ht : k < t.2.card) :
    P.load (P.update s k f) t ≤ P.load s t + 7*eps m := by
  have first (i : P.Now k) :
      P.bill (P.update s k f i.val) i.val t = P.c k t i (f i) := by
    rw [update,dif_pos i.property,c,if_pos ⟨(P.x_data i (mat.edge i).ne').2.2,ht⟩]
  have rest (i : {i // ¬P.uses i k}) :
      P.bill (P.update s k f i.val) i.val t = P.bill (s i.val) i.val t := by
    rw [update,dif_neg i.property]
  have eq (u : I → Cube m) : P.load u t =
      (∑ i : P.Now k, P.bill (u i.val) i.val t) +
      ∑ i : {i // ¬P.uses i k}, P.bill (u i.val) i.val t :=
    (Fintype.sum_subtype_add_sum_subtype (fun i => P.uses i k) _).symm
  rw [eq,eq]
  simp only [first,rest]
  have b := mat.drift t
  simp only [P.expect fr t ht] at b
  linarith

structure Future (s : I → Cube m) (k : ℕ) (z : I → ℕ → Cube m) : Prop where
  above : ∀ i j, k ≤ j → P.uses i j → s i ⊆ z i j
  rank : ∀ i j, k ≤ j → P.uses i j → (z i j).card = j
  chain : ∀ i j l, k ≤ j → j < l → P.uses i j → P.uses i l → z i j ⊆ z i l
  separate : ∀ i a j, k ≤ j → P.uses i j → P.uses a j → P.tag i j = P.tag a j →
    z i j = z a j → i = a

theorem extend (mat : P.Matched s k f) {z : I → ℕ → Cube m}
    (later : P.Future (P.update s k f) (k+1) z) :
    P.Future s k (fun i j => if j = k then P.update s k f i else z i j) := by
  constructor
  · intro i j kj hj
    by_cases e : j = k
    · subst j
      simpa only [if_true] using (current mat i hj).1
    rw [if_neg e]
    apply Subset.trans _ (later.above i j (by omega) hj)
    by_cases h : P.uses i k
    · exact (current mat i h).1
    · rw [update,dif_neg h]
  · intro i j kj hj
    by_cases e : j = k
    · subst j
      simpa only [if_true] using (current mat i hj).2
    rw [if_neg e]
    exact later.rank _ _ (by omega) hj
  · intro i j l kj jl hj hl
    rw [if_neg (by omega : l ≠ k)]
    by_cases e : j = k
    · rw [if_pos e]
      exact later.above _ _ (by omega) hl
    rw [if_neg e]
    exact later.chain _ _ _ (by omega) jl hj hl
  · intro i a j kj hi ha tag e
    by_cases h : j = k
    · subst j
      simp only [if_true,update,dif_pos hi,dif_pos ha] at e
      have t := (P.x_data _ (mat.edge ⟨i,hi⟩).ne').1
      have u := (P.x_data _ (mat.edge ⟨a,ha⟩).ne').1
      exact congrArg Subtype.val (mat.inj (Prod.ext (t.symm.trans (tag.trans u)) e))
    simp only [if_neg h] at e
    exact later.separate _ _ _ (by omega) hi ha tag e

theorem sweep (P : Plan I r m) {s : I → Cube m} {k : ℕ} (hm : Big m)
    (pick : ∀ (k : ℕ) (s : I → Cube m), P.From s k →
      (∀ y : Label r m, k ≤ y.2.card → P.load s y ≤ 1-4*eps m) →
      ∃ f, P.Matched s k f)
    (fr : P.From s k) (inv : ∀ t : Label r m, k ≤ t.2.card → P.load s t ≤ budget m k) :
    ∃ z, P.Future s k z := by
  by_cases e : k < m
  · obtain ⟨f,mat⟩ := pick k s fr (fun y h => (inv _ h).trans (budget_le hm e.le))
    have next : ∀ t : Label r m, k+1 ≤ t.2.card → P.load (P.update s k f) t ≤ budget m (k+1) := by
      intro t h
      rw [budget_step]
      exact (update_load mat fr t h).trans (add_le_add_right (inv t (by omega)) _)
    obtain ⟨z,hz⟩ := sweep P hm pick (update_from mat fr) next
    exact ⟨_,extend mat hz⟩
  · have empty (i j) (kj : k ≤ j) (hj : P.uses i j) : False := by
      have := (P.range i j hj).2
      have := hm.1
      omega
    exact ⟨fun _ _ => ∅,⟨fun i j kj hj => (empty i j kj hj).elim,
      fun i j kj hj => (empty i j kj hj).elim,fun i j _ kj _ hj => (empty i j kj hj).elim,
      fun i _ j kj hj => (empty i j kj hj).elim⟩⟩
termination_by m-k
decreasing_by omega

end Plan
end Step13
