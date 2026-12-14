import Capacity10

/-! Remove the parameter restrictions on the CLIQUE instance. Isolated
vertices are explicit. The branch choice tests sizes only, never a solution. -/
open OrdRanks OrdRanks.Clique Finset
namespace GraphCheck
set_option maxHeartbeats 1300000

structure Input where
  v : ℕ
  w : ℕ
  k : ℕ
  edge : Fin w ↪ Finset (Fin v)
  pair : ∀ e, (edge e).card = 2

def hasClique (G : Input) : Prop := ∃ S : Finset (Fin G.v), S.card = G.k ∧
   ∀ X ⊆ S, X.card = 2 → ∃ e, G.edge e = X

def starEdge : Fin 3 ↪ Finset (Fin 4) where
  toFun j := {0,j.succ}
  inj' := by
    intro i j eq
    change ({0,i.succ} : Finset (Fin 4)) = {0,j.succ} at eq
    have h : i.succ ∈ ({0,j.succ} : Finset (Fin 4)) :=
      by rw [← eq];simp
    simpa using h

def small (ok : Bool) : Instance where
  v := 4
  w := 3
  edge := starEdge
  k := if ok then 2 else 3
  pair := by
    intro j
    change ({0,j.succ} : Finset (Fin 4)).card = 2
    rw [card_insert_of_not_mem (by simp [eq_comm]),card_singleton]
  minK := by split <;> decide
  maxK := by split <;> decide
  enough := by split <;> decide

theorem small_yes : (small true).Yes := by
  let e : Fin (small true).w := ⟨0,by decide⟩
  refine ⟨(small true).edge e,(small true).pair e,?_⟩
  intro X h eq
  exact ⟨e,(eq_of_subset_of_card_le h (by rw [eq,(small true).pair])).symm⟩

theorem small_no : ¬ (small false).Yes := by
  rintro ⟨S,n,h⟩
  change S.card = 3 at n
  let z : Fin (small false).v := ⟨0,by decide⟩
  have lb : 2 ≤ (S.erase z).card := by
    by_cases hz : z ∈ S
    · rw [card_erase_of_mem hz];omega
    rw [erase_eq_of_not_mem hz];omega
  obtain ⟨X,inc,c⟩ := exists_subset_card_eq lb
  obtain ⟨j,e⟩ := h X (inc.trans (erase_subset _ _)) c
  have m : z ∈ (small false).edge j := mem_insert_self _ _
  rw [e] at m
  exact not_mem_erase z S (inc m)

theorem possible (G : Input) (h : hasClique G) :
    G.k ≤ G.v ∧ G.k.choose 2 ≤ G.w := by
  obtain ⟨S,hS,h⟩ := h
  have sub : S.powersetCard 2 ⊆ univ.image G.edge := by
    intro X m
    obtain ⟨le,c⟩ := mem_powersetCard.mp m
    obtain ⟨i,e⟩ := h X le c
    exact mem_image.mpr ⟨i,mem_univ _,e⟩
  have l := (card_le_card sub).trans card_image_le
  rw [card_powersetCard,hS,card_univ,Fintype.card_fin] at l
  exact ⟨by simpa [hS] using card_le_univ S,l⟩

def normal (G : Input) : Instance :=
  if fit : G.k ≤ G.v ∧ G.k.choose 2 ≤ G.w then
    if h : 2 ≤ G.k then ⟨G.v,G.w,G.k,G.edge,G.pair,h,fit.1,fit.2⟩
    else small true
  else small false

theorem correct (G : Input) : (normal G).Yes ↔ hasClique G := by
  unfold normal
  split
  · rename_i fit
    split
    · rfl
    · rename_i h
      obtain ⟨S,_,size⟩ := exists_subset_card_eq (show G.k ≤ (univ:Finset (Fin G.v)).card by
        simpa using fit.1)
      have a : hasClique G := by
        refine ⟨S,size,?_⟩
        intro X sub n
        have := card_le_card sub
        omega
      exact iff_of_true small_yes a
  · rename_i h
    exact iff_of_false small_no (fun c => h (possible G c))

theorem unrestricted (G : Input) :
    let H := normal G
    Fintype.card H.Point = 2^H.m ∧
    Fintype.card H.Point ≤ 64*(G.v+G.w+9)^2 ∧ Height H.Point (H.m+1) ∧
    (rho H.Point = H.m ↔ hasClique G) ∧ (rho H.Point = H.m+1 ↔ ¬hasClique G) := by
  obtain ⟨n,b,h,_,a,z⟩ := Instance.Point.reduction (normal G)
  have e : (normal G).v+(normal G).w+2 ≤ G.v+G.w+9 := by
    unfold normal
    split_ifs <;> simp [small]
  exact ⟨n,b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e 2)),h,
    a.trans (correct G),z.trans (not_congr (correct G))⟩

#print axioms unrestricted
end GraphCheck
