import OrdStitchHall

/-!
# Stitch one route while paying each deficit only once
-/
namespace Slots
open BooleanExtensions Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {N n m : ℕ}

theorem stitch_nonempty (A : Fin (n+1) → Finset (Cube N)) (d : Fin (n+1) → ℝ)
    (p : ∀ i, 0 ≤ d i)
    (h : ∀ j k : Fin (n+1), k.val = j.val+1 → Defect (A j) (A k) (d j))
    (room : (m : ℝ) + ∑ i, d i ≤ (A 0).card) :
    ∃ f : Fin (n+1) → Fin m → Cube N,
      (∀ i, Function.Injective (f i)) ∧ (∀ i x, f i x ∈ A i) ∧
      ∀ x, Monotone (fun i => f i x) := by
  induction n with
  | zero =>
    have le : m ≤ (A 0).card := by
      have a : 0 ≤ ∑ i, d i := sum_nonneg (fun i _ => p i)
      exact_mod_cast (show (m:ℝ) ≤ (A 0).card by linarith)
    obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := A 0)
      (by rw [Fintype.card_fin,Fintype.card_coe]; exact le)
    refine ⟨fun _ x => (v x).val,fun _ => Subtype.val_injective.comp v.injective,
      fun i x => ?_,fun _ _ _ _ => le_rfl⟩
    rw [Fin.eq_zero i]
    exact (v x).property
  | succ n ih =>
    obtain ⟨U,prev,sub,loss,inj,edge⟩ :=
      (h 0 (Fin.succ 0) rfl).matching (p 0)
    let R (j : Fin (n+1)) := if j = 0 then U else A j.succ
    have subR (j : Fin (n+1)) : R j ⊆ A j.succ := by
      by_cases e : j = 0
      · subst j; simpa [R] using sub
      simp [R,e]
    have step (j k : Fin (n+1)) (e : k.val = j.val+1) :
        Defect (R j) (R k) (d j.succ) := by
      have ne : k ≠ 0 := by intro eq; subst k; simp at e
      rw [show R k = A k.succ from if_neg ne]
      exact (h _ _ (by simp only [Fin.val_succ]; omega)).restrict (subR j)
    have z : R 0 = U := if_pos rfl
    have b : (m:ℝ) + ∑ j : Fin (n+1), d j.succ ≤ (R 0).card := by
      rw [z]
      rw [Fin.sum_univ_succ] at room
      linarith
    obtain ⟨g,gi,gm,go⟩ := ih R (fun j => d j.succ) (fun j => p j.succ) step b
    have gu (x) : g 0 x ∈ U := z ▸ gm 0 x
    let f : Fin (n+1+1) → Fin m → Cube N := Fin.cons (fun x => prev (g 0 x)) g
    have f0 (x) : f 0 x = prev (g 0 x) := rfl
    have fs (i : Fin (n+1)) (x) : f i.succ x = g i x := by simp [f]
    refine ⟨f,?_,?_,?_⟩
    · intro j x y eq
      cases j using Fin.cases with
      | zero => exact gi 0 (inj (gu x) (gu y) eq)
      | succ j =>
        rw [fs,fs] at eq
        exact gi j eq
    · intro j x
      cases j using Fin.cases with
      | zero => exact (edge _ (gu x)).1
      | succ j =>
        rw [fs]
        exact subR j (gm _ _)
    intro x i j le
    dsimp only
    cases j using Fin.cases with
    | zero =>
      have e : i = 0 := le_antisymm le (Fin.zero_le _)
      rw [e]
    | succ j =>
      rw [fs]
      cases i using Fin.cases with
      | zero =>
        rw [f0]
        exact (edge _ (gu x)).2.trans (go x (Fin.zero_le j))
      | succ i =>
        rw [fs]
        exact go x (Fin.succ_le_succ_iff.mp le)

theorem stitch_route (A : Fin n → Finset (Cube N)) (d : Fin n → ℝ)
    (p : ∀ i, 0 ≤ d i)
    (h : ∀ j k : Fin n, k.val = j.val+1 → Defect (A j) (A k) (d j))
    (room : ∀ u : 0 < n, (m : ℝ) + ∑ i, d i ≤ (A ⟨0,u⟩).card) :
    ∃ f : Fin n → Fin m → Cube N,
      (∀ i, Function.Injective (f i)) ∧ (∀ i x, f i x ∈ A i) ∧
      ∀ x, Monotone (fun i => f i x) := by
  cases n with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun _ i => i.elim0⟩
  | succ n => exact stitch_nonempty A d p h (room (Nat.succ_pos n))

#print axioms stitch_route
end
end Slots
