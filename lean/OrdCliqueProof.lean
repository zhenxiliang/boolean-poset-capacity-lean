import OrdClique

/-!
# Correctness of the clique reduction, including saturation
-/
namespace OrdRanks.Clique.Instance
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {G : Instance}

def Inside (S : Finset (Fin G.v)) (E : Finset (Fin G.w)) :=
  ∀ e ∈ E, G.edge e ⊆ S

theorem clique_count : G.Yes ↔ ∃ (S : Finset (Fin G.v)) (E : Finset (Fin G.w)),
    S.card = G.k ∧ E.card = G.b ∧ Inside (G := G) S E := by
  constructor
  · rintro ⟨S,s,c⟩
    let E := univ.filter (fun e => G.edge e ⊆ S)
    have e : E.image G.edge = powersetCard 2 S := by
      ext X
      constructor
      · intro h
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact mem_powersetCard.mpr ⟨(mem_filter.mp hj).2,G.pair j⟩
      intro h
      obtain ⟨u,l⟩ := mem_powersetCard.mp h
      obtain ⟨j,rfl⟩ := c X u l
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,u⟩)
    refine ⟨S,E,s,?_,fun _ h => (mem_filter.mp h).2⟩
    rw [← card_image_of_injective E G.edge.injective,e,card_powersetCard,s]
    rfl
  rintro ⟨S,E,s,l,h⟩
  have sub : E.image G.edge ⊆ powersetCard 2 S := image_subset_iff.mpr
    (fun e he => mem_powersetCard.mpr ⟨h e he,G.pair e⟩)
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ G.edge.injective,card_powersetCard,l,s]; exact le_rfl)
  refine ⟨S,s,?_⟩
  intro X u q
  have x : X ∈ E.image G.edge := eq.symm ▸ mem_powersetCard.mpr ⟨u,q⟩
  obtain ⟨e,_,r⟩ := mem_image.mp x
  exact ⟨e,r⟩

namespace Point

def assign (S : Finset (Fin G.v)) (E : Finset (Fin G.w)) : Point G → Fin (G.m+1)
  | anchor x => x.level
  | vertex v => if v ∈ S then G.A else G.B
  | edge e => if e ∈ E then G.B else G.C

theorem assign_bounds (S : Finset (Fin G.v)) (E : Finset (Fin G.w)) (x : Point G) :
    lo x ≤ assign S E x ∧ assign S E x ≤ hi x := by
  cases x
  · exact ⟨le_rfl,le_rfl⟩
  · simp only [assign,lo,hi]
    split <;> simp [G.AB.le]
  simp only [assign,lo,hi]
  split <;> simp [G.BC.le]

theorem assign_mono {S : Finset (Fin G.v)} {E : Finset (Fin G.w)} :
    StrictMono (assign (G := G) S E) ↔ Inside (G := G) S E := by
  constructor
  · intro h e he v hv
    have l := h (lt_iff.mpr (.inr (show Inc (vertex v : Point G) (edge e) from hv)))
    by_contra n
    simp [assign,he,n] at l
  intro h x y l
  rcases lt_iff.mp l with sep|i
  · exact (assign_bounds S E x).2.trans_lt (sep.trans_le (assign_bounds S E y).1)
  cases x <;> cases y <;> simp only [Inc] at i
  rename_i v e
  by_cases he : e ∈ E
  · simp [assign,he,h e he i,G.AB]
  simp only [assign,if_neg he]
  split
  · exact G.AC
  exact G.BC

theorem rigid {f : Point G → Fin (G.m+1)} (h : StrictMono f) :
    ∃ (S : Finset (Fin G.v)) (E : Finset (Fin G.w)), f = assign S E := by
  let S := univ.filter (fun v => f (vertex v) = G.A)
  let E := univ.filter (fun e => f (edge e) = G.B)
  refine ⟨S,E,?_⟩
  funext x
  obtain ⟨l,u⟩ := forced h x
  cases x with
  | anchor x => exact le_antisymm u l
  | vertex v =>
    simp only [assign,S,mem_filter,mem_univ,true_and]
    split
    · assumption
    simp only [lo,hi] at l u
    have eq : G.A.val+1 = G.B.val := rfl
    omega
  | edge e =>
    simp only [assign,E,mem_filter,mem_univ,true_and]
    split
    · assumption
    simp only [lo,hi] at l u
    have eq : G.B.val+1 = G.C.val := rfl
    omega

theorem double_count {n k : ℕ} (S : Finset (Fin n)) (a b i : Fin k) :
    (∑ x, if (if x ∈ S then a else b) = i then 1 else 0) =
      (if i = a then S.card else 0) + (if i = b then n-S.card else 0) := by
  have eq (x : Fin n) : (if (if x ∈ S then a else b) = i then 1 else 0) =
      (if i = a then (if x ∈ S then 1 else 0) else 0) +
      (if i = b then (if x ∈ Sᶜ then 1 else 0) else 0) := by
    by_cases p : x ∈ S <;> simp [p,eq_comm]
  simp_rw [eq]
  rw [sum_add_distrib]
  rw [sum_ite_irrel,sum_ite_irrel]
  simp only [sum_const_zero,←card_filter,filter_mem_eq_inter,univ_inter,
    card_compl,Fintype.card_fin]

theorem assigned_count (S : Finset (Fin G.v)) (E : Finset (Fin G.w)) (i : Fin (G.m+1)) :
    count (assign (G := G) S E) i = G.fixed i + (if i = G.A then S.card else 0) +
      (if i = G.B then G.v-S.card+E.card else 0) + (if i = G.C then G.w-E.card else 0) := by
  have eq : (∑ x : K G.fixed, if x.level = i then 1 else 0) = G.fixed i := by
    rw [Fintype.sum_equiv (levels G.fixed) (fun x => if x.level = i then 1 else 0)
      (fun x => if x.1 = i then 1 else 0) (fun _ => rfl),Fintype.sum_sigma]
    have one (j : Fin (G.m+1)) : (∑ _ : Fin (G.fixed j), if j = i then 1 else 0) =
        (if j = i then G.fixed j else 0) := by by_cases e : j = i <;> simp [e]
    simp_rw [one]
    simp
  let r : (K G.fixed ⊕ Fin G.v ⊕ Fin G.w) → Fin (G.m+1)
    | .inl x => x.level
    | .inr (.inl v) => if v ∈ S then G.A else G.B
    | .inr (.inr e) => if e ∈ E then G.B else G.C
  rw [count,card_filter,Fintype.sum_equiv (equiv G)
    (fun x => if assign (G := G) S E x = i then 1 else 0)
    (fun x => if r x = i then 1 else 0) (by intro x; cases x <;> rfl),
    Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [r]
  rw [eq,double_count S,double_count E]
  split <;> split <;> split <;> omega

theorem forced_count {P : Type} [PartialOrder P] [Fintype P] {m : ℕ}
    (c : Fintype.card P = 2^m) {f : P → Fin (m+1)} (h : FitsRanks f (bin m))
    (i : Fin (m+1)) : count f i = bin m i :=
  (sum_eq_sum_iff_of_le (s := univ) (fun j _ => h.2 j)).mp
    (by rw [count_sum,bin_sum,c]) i (mem_univ _)

theorem correct (G : Instance) : Feasible (Point G) G.m ↔ G.Yes := by
  rw [clique_count]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨S,E,rfl⟩ := rigid hf.1
    have tot := forced_count (size G) hf
    have a := tot G.A
    have c := tot G.C
    rw [assigned_count,← G.fixed_add, reserve] at a c
    simp only [G.AB.ne,G.AC.ne,Ne.symm G.AC.ne,Ne.symm G.BC.ne,ite_false,ite_true] at a c
    have w : E.card ≤ G.w := by simpa using card_le_univ E
    have b : G.b ≤ G.w := G.enough
    exact ⟨S,E,by omega,by omega,assign_mono.mp hf.1⟩
  rintro ⟨S,E,a,c,h⟩
  refine ⟨assign S E,assign_mono.mpr h,?_⟩
  intro i
  rw [assigned_count,a,c,← G.fixed_add,reserve]
  omega

#print axioms correct
end Point
end
end OrdRanks.Clique.Instance
