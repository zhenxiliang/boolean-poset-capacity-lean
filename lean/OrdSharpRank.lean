import OrdSlots

/-!
# Sharp examples and the complete rank-capacity spectrum (R3)
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {t s i j N : ℕ}

theorem critical_fits (p : 0 < s) (u : i+s ≤ t+1) :
    Feasible (K (critical s (left t i).card (right t (i+s)).card)) (t+1) := by
  let a := critical s (left t i).card (right t (i+s)).card
  let S (j : Fin (s+1)) := univ.filter (fun x : T (t+1) =>
    (j.val ≠ 0 → i+j.val ≤ x.level.val) ∧ (j.val ≠ s → x.level.val ≤ i+j.val))
  have cap (j : Fin (s+1)) : a j ≤ (S j).card := by
    by_cases z : j = 0
    · subst j
      unfold a
      rw [critical_lo p]
      apply (left_grows (show i ≤ t by omega)).trans
      apply card_le_card
      intro x hx
      have := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _,by simp; omega⟩
    by_cases e : j = Fin.last s
    · subst j
      unfold a
      rw [critical_hi p]
      apply (right_grows u).trans
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,fun _ => (mem_filter.mp hx).2,fun ne => (ne rfl).elim⟩
    have eq : a j = 1 := by simp [a,critical,z,e]
    rw [eq]
    let y : Fin (t+1+1) := ⟨i+j.val,by omega⟩
    exact card_pos.mpr ⟨⟨y,⟨0,bin_pos _ y⟩⟩,mem_filter.mpr
      ⟨mem_univ _,fun _ => le_rfl,fun _ => le_rfl⟩⟩
  have ex (j : Fin (s+1)) : Nonempty (Fin (a j) ↪ S j) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,Fintype.card_coe]; exact cap j)
  let g := fun j => Classical.choice (ex j)
  let f : K a → T (t+1) := fun x => (g x.level x.key).val
  have strict {x y : K a} (l : x.level < y.level) : f x < f y := by
    have lo := (mem_filter.mp (show f y ∈ S y.level from (g _ _).property)).2.1
      (show y.level.val ≠ 0 by omega)
    have hi := (mem_filter.mp (show f x ∈ S x.level from (g _ _).property)).2.2
      (show x.level.val ≠ s by omega)
    exact K_lt.mpr (by omega)
  apply feasible_iff.mpr
  refine ⟨f,?_,?_⟩
  · rintro ⟨j,x⟩ ⟨k,y⟩ eq
    rcases lt_trichotomy j k with l|rfl|l
    · exact ((strict l).ne eq).elim
    · rw [show x = y from (g j).injective (Subtype.ext eq)]
    exact ((strict l).ne eq.symm).elim
  intro x y le
  rcases le.eq_or_lt with rfl|h
  · exact le_rfl
  exact (strict (K_lt.mp h)).le

theorem critical_bad (p : 0 < s) (i t : ℕ) :
    ¬ Feasible (K (critical s (left t i).card (right t (i+s)).card)) t := by
  let a := critical s (left t i).card (right t (i+s)).card
  intro h
  obtain ⟨f,hf,hm⟩ := feasible_iff.mp h
  have cross {x y : K a} (l : x.level < y.level) :
      (f x).level.val < (f y).level.val :=
    K_lt.mp (lt_of_le_of_ne (hm (Or.inr l)) (hf.ne (K_lt.mpr l).ne))
  have pigeon (j : Fin (s+1)) (S : Finset (T t)) (le : S.card < a j) :
      ∃ x : Fin (a j), f ⟨j,x⟩ ∉ S := by
    by_contra! z
    have c := Fintype.card_le_of_injective (fun x => (⟨f ⟨j,x⟩,z x⟩ : S))
      (by
        intro x y e
        have eq := hf (congrArg Subtype.val e)
        simpa using eq)
    rw [Fintype.card_fin,Fintype.card_coe] at c
    exact not_le_of_gt le c
  obtain ⟨x,hx⟩ := pigeon 0 (left t i) (by unfold a; rw [critical_lo p]; omega)
  obtain ⟨y,hy⟩ := pigeon (Fin.last s) (right t (i+s)) (by unfold a; rw [critical_hi p]; omega)
  have lo : i ≤ (f ⟨0,x⟩).level.val :=
    le_of_not_gt (fun l => hx (mem_filter.mpr ⟨mem_univ _,l⟩))
  have chain (k : ℕ) (l : k ≤ s) (z : Fin (a ⟨k,by omega⟩)) (nz : k ≠ 0) :
      i+k ≤ (f ⟨⟨k,by omega⟩,z⟩).level.val := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases e : k = 0
      · subst k
        exact Nat.lt_of_le_of_lt lo (cross (show (0 : Fin (s+1)) < ⟨1,by omega⟩ from Nat.zero_lt_one))
      let w : Fin (a ⟨k,by omega⟩) := ⟨0,critical_pos _ _ _ _⟩
      exact Nat.lt_of_le_of_lt (ih (by omega) w e) (cross (show
        (⟨k,by omega⟩ : Fin (s+1)) < ⟨k+1,by omega⟩ from Nat.lt_succ_self _))
  exact hy (mem_filter.mpr ⟨mem_univ _,chain s le_rfl y p.ne'⟩)

def RankAt (N h m : ℕ) := ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
    Fintype.card P = N ∧ Height P h ∧ rho P = m

theorem realize_rank (p : 0 < s) (u : s ≤ t+1)
    (l : 2^t - largest t s + s < N) (v : N ≤ 2^(t+1)) :
    RankAt N (s+1) (t+1) := by
  let i := center t s
  let a := critical s (left t i).card (right t (i+s)).card
  have size : Fintype.card (K a) ≤ N := by
    rw [card_K]
    unfold a i
    rw [critical_sum]
    have := regions_sum t s
    omega
  let k := N - Fintype.card (K a)
  have eq : Fintype.card (K a) + k = N := by unfold k; omega
  have b : Feasible (K a) (t+1) := critical_fits p (by unfold i center; omega)
  have f : Feasible (Pad (K a) k) (t+1) := feasible_iff.mpr
    (Pad.extend (feasible_iff.mp b) (by rw [eq,card_T]; exact v))
  refine ⟨Pad (K a) k,inferInstance,inferInstance,Pad.card_pad.trans eq,
    pad_height (critical_pos _ _ _) (Nat.succ_pos _) k,le_antisymm (rho_le f) ?_⟩
  by_contra! z
  have bad := feasible_iff.mp (rho_iff.mp (show rho (Pad (K a) k) ≤ t by omega))
  exact critical_bad p i t (feasible_iff.mpr (Pad.core.trans bad))

/-- R3 for heights at least two. Parameter m=t+1 ranges over all positive ranks. -/
theorem rank_height_spectrum (p : 0 < s) :
    RankAt N (s+1) (t+1) ↔ s ≤ t+1 ∧ 2^t - largest t s + s < N ∧ N ≤ 2^(t+1) := by
  constructor
  · rintro ⟨P,u,o,rfl,c,e⟩
    have z := chain_rho c.1
    have l : s ≤ t+1 := by omega
    exact ⟨l,rank_height_necessary p l c (fun h => by have := rho_le h; omega),
      e ▸ volume (rho_spec P)⟩
  exact fun h => realize_rank p h.1 h.2.1 h.2.2

#print axioms critical_bad
#print axioms rank_height_spectrum
end
end OrdRanks
