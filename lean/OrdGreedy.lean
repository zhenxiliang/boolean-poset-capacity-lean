import OrdHeightRange

/-!
# Greedy rank schedules. A certificate for the height bound in R3

An unschedulable order admits a set of fewer than h slots whose combined
unused capacities explain the deficit. The proof applies to any positive
capacity table, not just binomial coefficients.
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P] {n h : ℕ}

abbrev Rest (X : Finset P) := {x : P // x ∉ X}

omit [PartialOrder P] in
theorem rest_card (X : Finset P) : Fintype.card (Rest X) + X.card = Fintype.card P := by
  rw [Fintype.card_subtype_compl,Fintype.card_coe]
  exact Nat.sub_add_cancel (card_le_univ X)

def Table (P : Type) [PartialOrder P] [Fintype P] {n : ℕ} (c : Fin n → ℕ) :=
  ∃ t : P → Fin n, FitsRanks t c

theorem table_empty {c : Fin n → ℕ} (e : Fintype.card P = 0) : Table P c := by
  letI : IsEmpty P := Fintype.card_eq_zero_iff.mp e
  refine ⟨isEmptyElim,fun x => isEmptyElim x,fun i => ?_⟩
  exact (card_le_univ _).trans (e.le.trans (Nat.zero_le _))

theorem first_slot {c : Fin (n+1) → ℕ} {X : Finset P}
    (minimal : ∀ x y : P, x < y → y ∉ X) (cap : X.card ≤ c 0)
    (b : Table (Rest X) (fun i : Fin n => c i.succ)) : Table P c := by
  obtain ⟨t,ht,ct⟩ := b
  let u : P → Fin (n+1) := fun x => if e : x ∈ X then 0 else (t ⟨x,e⟩).succ
  refine ⟨u,?_,?_⟩
  · intro x y lt
    unfold u
    rw [dif_neg (minimal x y lt)]
    split
    · exact Fin.succ_pos _
    · exact Fin.succ_lt_succ_iff.mpr (ht (show (⟨x,by assumption⟩ : Rest X) <
        ⟨y,minimal x y lt⟩ from lt))
  intro j
  cases j using Fin.cases with
  | zero =>
    have e : univ.filter (fun x => u x = 0) = X := by
      ext x
      by_cases m : x ∈ X <;> simp [u,m]
    rwa [count,e]
  | succ i =>
    apply le_trans _ (ct i)
    apply card_le_card_of_surjOn Subtype.val
    intro x hx
    have e := (mem_filter.mp hx).2
    by_cases m : x ∈ X
    · simp [u,m] at e
      exact (Fin.succ_ne_zero _ e.symm).elim
    have eq : t ⟨x,m⟩ = i := by simpa [u,m] using e
    exact ⟨⟨x,m⟩,mem_filter.mpr ⟨mem_univ _,eq⟩,rfl⟩

theorem deficit {c : Fin n → ℕ} (p : ∀ i, 0 < c i) {t : P → Fin h} (ht : StrictMono t)
    (bad : ¬Table P c) :
    ∃ S : Finset (Fin n), S.card < h ∧
      (∑ i, c i) < Fintype.card P + ∑ i ∈ S, (c i-1) := by
  induction n generalizing P h with
  | zero =>
    have ne : Fintype.card P ≠ 0 := fun e => bad (table_empty e)
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero ne)
    exact ⟨∅,by simp; have := (t x).isLt; omega,by simp; omega⟩
  | succ n ih =>
    have ne : Fintype.card P ≠ 0 := fun e => bad (table_empty e)
    have hn : (univ : Finset P).Nonempty := card_pos.mp (by rw [card_univ]; omega)
    obtain ⟨z,_,hz⟩ := exists_min_image univ t hn
    let B := univ.filter (fun x => t x = t z)
    have bz : z ∈ B := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have min (x y : P) (l : x < y) : y ∉ B := by
      intro m
      exact not_le_of_gt (ht l) (((mem_filter.mp m).2).le.trans (hz x (mem_univ _)))
    let r : Fin n → ℕ := fun i => c i.succ
    have pr (i : Fin n) : 0 < r i := p _
    have red (X : Finset P) (s : X ⊆ B) (u : X.card ≤ c 0) : ¬Table (Rest X) r :=
      fun f => bad (first_slot (fun x y l e => min x y l (s e)) u f)
    rw [Fin.sum_univ_succ]
    by_cases b : c 0 ≤ B.card
    · obtain ⟨X,s,e⟩ := le_card_iff_exists_subset_card.mp b
      let v : Rest X → Fin h := fun x => t x.val
      have hv : StrictMono v := fun _ _ l => ht l
      obtain ⟨S,l,m⟩ := ih pr hv (red X s e.le)
      refine ⟨S.image Fin.succ,by rwa [card_image_of_injective _ (Fin.succ_injective _)],?_⟩
      rw [sum_image (Fin.succ_injective _).injOn]
      have eq := rest_card X
      unfold r at m
      omega
    have pos := card_pos.mpr (show B.Nonempty from ⟨z,bz⟩)
    have large (x : Rest B) : t z < t x.val :=
      lt_of_le_of_ne (hz x.val (mem_univ _)) (fun e =>
        x.property (mem_filter.mpr ⟨mem_univ _,e.symm⟩))
    let v : Rest B → Fin (h-1) := fun x => ⟨(t x.val).val-1,by have := large x; omega⟩
    have hv : StrictMono v := by
      intro x y l
      have a := large x
      have u := ht (show x.val < y.val from l)
      simp only [v,Fin.lt_def]
      omega
    obtain ⟨S,l,m⟩ := ih pr hv (red B Subset.rfl (by omega))
    have nz : (0 : Fin (n+1)) ∉ S.image Fin.succ := by simp
    refine ⟨insert 0 (S.image Fin.succ),?_,?_⟩
    · rw [card_insert_of_not_mem nz,card_image_of_injective _ (Fin.succ_injective _)]
      omega
    rw [sum_insert nz,sum_image (Fin.succ_injective _).injOn]
    have eq := rest_card B
    unfold r at m
    omega

#print axioms deficit
end
end OrdRanks
