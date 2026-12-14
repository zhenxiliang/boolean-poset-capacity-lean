import OrdGreedy

/-!
# Work-conserving rank schedules

Minimizing the sum of the assigned times gives a feasible schedule that
always takes as many currently minimal points as possible. Different
choices among available minimal points may still give different outcomes.
-/
namespace OrdRanks
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P] {n : ℕ}

def enabled (t : P → Fin n) (i : Fin n) :=
  univ.filter fun x => i ≤ t x ∧ ∀ y, y < x → t y < i

def Eager (t : P → Fin n) (c : Fin n → ℕ) :=
  ∀ i, (∀ x, t x = i → x ∈ enabled t i) ∧ count t i = min (enabled t i).card (c i)

theorem eager_iff {c : Fin n → ℕ} : Table P c ↔ ∃ t : P → Fin n, Eager t c := by
  constructor
  · rintro ⟨f,v⟩
    let V := univ.filter (fun t : P → Fin n => FitsRanks t c)
    let total (t : P → Fin n) := ∑ x, (t x).val
    obtain ⟨t,h,hs⟩ := exists_min_image V total ⟨f,mem_filter.mpr ⟨mem_univ _,v⟩⟩
    obtain ⟨ht,ct⟩ := (mem_filter.mp h).2
    refine ⟨t,?_⟩
    intro i
    have inc (x : P) (e : t x = i) : x ∈ enabled t i := by
      subst i
      exact mem_filter.mpr ⟨mem_univ _,le_rfl,fun _ l => ht l⟩
    let A := univ.filter (fun x => t x = i)
    have le : A.card ≤ (enabled t i).card :=
      card_le_card (fun _ hx => inc _ (mem_filter.mp hx).2)
    refine ⟨inc,le_antisymm (le_min le (ct i)) ?_⟩
    by_contra! b
    obtain ⟨b₁,b₂⟩ := lt_min_iff.mp b
    obtain ⟨z,hz,nz⟩ := exists_mem_not_mem_of_card_lt_card (s := A) b₁
    obtain ⟨l,prev⟩ := (mem_filter.mp hz).2
    have lt : i < t z := lt_of_le_of_ne l (fun e => nz (mem_filter.mpr ⟨mem_univ _,e.symm⟩))
    let u : P → Fin n := fun x => if x = z then i else t x
    have earlier (x : P) : u x ≤ t x := by
      by_cases e : x = z
      · subst x; exact (if_pos rfl : u z = i).le.trans l
      exact (if_neg e : u x = t x).le
    have good : FitsRanks u c := by
      constructor
      · intro x y d
        by_cases e : y = z
        · subst y
          exact (earlier x).trans_lt ((prev x d).trans_eq (if_pos rfl : u z = i).symm)
        exact (earlier x).trans_lt ((ht d).trans_eq (if_neg e : u y = t y).symm)
      intro j
      by_cases e : j = i
      · subst j
        have sub : univ.filter (fun x => u x = i) ⊆ insert z A := by
          intro x hx
          by_cases ex : x = z
          · exact mem_insert.mpr (.inl ex)
          exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,
            (if_neg ex : u x = t x).symm.trans (mem_filter.mp hx).2⟩))
        exact (card_le_card sub).trans ((card_insert_le z A).trans b₂)
      apply le_trans _ (ct j)
      apply card_le_card
      intro x hx
      obtain ⟨m,eq⟩ := mem_filter.mp hx
      unfold u at eq
      split at eq
      · exact (e eq.symm).elim
      exact mem_filter.mpr ⟨m,eq⟩
    have small : total u < total t := by
      apply sum_lt_sum (f := fun x => (u x).val) (g := fun x => (t x).val)
        (fun x _ => earlier x)
      refine ⟨z,mem_univ _,?_⟩
      show u z < t z
      exact (if_pos rfl : u z = i).trans_lt lt
    exact not_le_of_gt small (hs u (mem_filter.mpr ⟨mem_univ _,good⟩))
  rintro ⟨t,h⟩
  exact ⟨t,fun x y l => (mem_filter.mp ((h (t y)).1 y rfl)).2.2 x l,
    fun i => (h i).2.le.trans (min_le_right _ _)⟩

theorem eager_rho {m : ℕ} :
    rho P ≤ m ↔ ∃ t : P → Fin (m+1), Eager t (bin m) :=
  rho_iff.trans eager_iff

abbrev Pairs (P : Type) :=
  {x : Finset P × Finset P // Disjoint x.1 x.2}

omit [PartialOrder P] in
theorem pairs_bound (P : Type) [Fintype P] : Fintype.card (Pairs P) ≤ 3^(Fintype.card P) := by
  let f : Pairs P → P → Fin 3 := fun e x =>
    if x ∈ e.val.1 then 1 else if x ∈ e.val.2 then 2 else 0
  have a (e : Pairs P) (x : P) : f e x = 1 ↔ x ∈ e.val.1 := by
    unfold f
    split <;> simp_all only [iff_true,true_iff]
    split <;> simp_all
  have b (e : Pairs P) (x : P) : f e x = 2 ↔ x ∈ e.val.2 := by
    by_cases l : x ∈ e.val.1
    · simp [f,l,disjoint_left.mp e.property l]
    by_cases u : x ∈ e.val.2 <;> simp [f,l,u]
  have inj : Function.Injective f := by
    intro u v eq
    apply Subtype.ext
    exact Prod.ext (Finset.ext (fun x => by rw [←a,eq,a]))
      (Finset.ext (fun x => by rw [←b,eq,b]))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

#print axioms eager_rho
#print axioms pairs_bound
end
end OrdRanks
