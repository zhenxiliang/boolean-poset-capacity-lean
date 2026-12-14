import OrdSmallSpan

/-!
# Rank span for the critical height examples

An arbitrary number of isolated points can be inserted without changing
rank span. Give the old points one common block of ones. New labels
miss one coordinate of that block and receive compensating coordinates.
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P] {t s N : ℕ}

theorem isolate_span (P : Type) [Fintype P] [PartialOrder P] (k : ℕ) :
    span (Pad P k) = span P := by
  apply le_antisymm _ (span_into Pad.core)
  obtain ⟨n,b,f,hf,h⟩ := span_spec P
  let g : Pad P k → Cube (k+n+(b+1))
    | .point x => join (join ((univ : Cube k),f x),∅)
    | .extra i => join (join (univ.erase i,(∅ : Cube n)),univ)
  have ne (x : P) (i : Fin k) : g (.point x) ≠ g (.extra i) := by
    intro e
    have eq := congrArg Prod.snd (join_inj e)
    have z : (∅ : Cube (b+1)) = univ := eq
    have := congrArg Finset.card z
    simp at this
  refine span_le ⟨_,k+b,g,⟨?_,?_⟩,?_⟩
  · intro x y eq
    cases x <;> cases y
    · have l := congrArg Prod.fst (join_inj eq)
      have a := congrArg Prod.snd (join_inj l)
      exact congrArg Pad.point (hf.1 a)
    · exact (ne _ _ eq).elim
    · exact (ne _ _ eq.symm).elim
    have l := congrArg Prod.fst (join_inj eq)
    have a := congrArg Prod.fst (join_inj l)
    exact congrArg Pad.extra ((erase_inj _ (mem_univ _)).mp a)
  · intro x y l
    change Pad.rel x y at l
    cases x <;> cases y <;> simp only [Pad.rel] at l
    · exact join_mono ⟨join_mono ⟨le_rfl,hf.2 l⟩,le_rfl⟩
    rw [l]
  intro x
  cases x with
  | point x =>
    simp only [g,join_card,card_fin,card_empty]
    have := h x
    omega
  | extra i =>
    simp only [g,join_card,card_fin,card_empty,card_erase_of_mem (mem_univ i)]
    have := i.isLt
    omega

theorem span_critical (s a b : ℕ) :
    span (K (critical (s+2) a b)) = s+2 := by
  exact only_middle _ (critical_pos _ _ _) (fun i l r => by simp [critical,l,r])

/-- R3 with the extra conclusion e=h-1 for h at least three. -/
theorem small_span_rank (p : 2 ≤ s) :
    (∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
      Fintype.card P = N ∧ Height P (s+1) ∧ rho P = t+1 ∧ span P = s) ↔
    s ≤ t+1 ∧ 2^t - largest t s + s < N ∧ N ≤ 2^(t+1) := by
  have ps : 0 < s := by omega
  constructor
  · rintro ⟨P,f,o,n,c,e,_⟩
    exact (rank_height_spectrum ps).mp ⟨P,f,o,n,c,e⟩
  rintro ⟨u,l,v⟩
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
  have b : Feasible (K a) (t+1) := critical_fits ps (by unfold i center; omega)
  have f : Feasible (Pad (K a) k) (t+1) := feasible_iff.mpr
    (Pad.extend (feasible_iff.mp b) (by rw [eq,card_T]; exact v))
  refine ⟨Pad (K a) k,inferInstance,inferInstance,Pad.card_pad.trans eq,
    pad_height (critical_pos _ _ _) (Nat.succ_pos _) k,le_antisymm (rho_le f) ?_,?_⟩
  · by_contra! z
    have bad := feasible_iff.mp (rho_iff.mp (show rho (Pad (K a) k) ≤ t by omega))
    exact critical_bad ps i t (feasible_iff.mpr (Pad.core.trans bad))
  rw [isolate_span]
  unfold a
  obtain ⟨j,ej⟩ := Nat.exists_eq_add_of_le p
  rw [Nat.add_comm] at ej
  subst s
  exact span_critical _ _ _

#print axioms isolate_span
#print axioms small_span_rank
end
end OrdRanks
