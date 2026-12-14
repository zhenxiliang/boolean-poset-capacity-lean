import OrdStitchRoute

/-!
# Simultaneous packing of all routes

Within a colour, a label's rank recovers its position on the route.
Across colours, the paint of a label recovers the copy and the group.
-/
namespace Slots
open Finset BooleanExtensions SymmetricChains
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

theorem painted_info {I : Type} {N j : ℕ} {i : I} {z : Cube N → Option I}
    {X : Cube N} (h : X ∈ painted z i j) : X.card = j ∧ z X = some i :=
  (mem_filter.mp h).2

theorem stitch {G : Type} [Fintype G] {c : G → ℕ} {p : G → ℝ} {len : ℕ → G → ℕ}
    {N q : ℕ} {F : Tracks (Copies c) (fun i => len N i.fst) N q}
    {z : Cube N → Option (Copies c)} {d : ∀ i : Copies c, Fin (len N i.fst) → ℝ}
    {count : G → ℕ}
    (ready : Ready F z d (fun i => count i.fst))
    (many : ∀ g, ⌊p g*(width N:ℝ)⌋₊ ≤ c g * count g) :
    LongChains.Critical.Packed p len N := by
  let need (g : G) := ⌊p g*(width N:ℝ)⌋₊
  have ex (g : G) : Nonempty (Fin (need g) ↪ Fin (c g) × Fin (count g)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact many g
  let splitKey (g : G) := Classical.choice (ex g)
  let tag (g : G) (x : Fin (need g)) : Copies c := ⟨g,(splitKey g x).1⟩
  choose a inj mem mono using fun i : Copies c =>
    stitch_route (m := count i.fst) (fun j => painted z i (F.row i j)) (d i)
      (ready.1 i) (ready.2.1 i) (ready.2.2 i)
  let f : (Σ g, Fin (need g) × Fin (len N g)) → Cube N := fun x =>
    a (tag x.1 x.2.1) x.2.2 (splitKey x.1 x.2.1).2
  have info (g) (x : Fin (need g)) (j : Fin (len N g)) :
      (f ⟨g,x,j⟩).card = F.row (tag g x) j ∧ z (f ⟨g,x,j⟩) = some (tag g x) :=
    painted_info (mem (tag g x) j (splitKey g x).2)
  refine ⟨f,?_,?_⟩
  · rintro ⟨g,x,i⟩ ⟨h,y,j⟩ eq
    have col : tag g x = tag h y := Option.some.inj
      ((info g x i).2.symm.trans ((congrArg z eq).trans (info h y j).2))
    have group : g = h := congrArg Sigma.fst col
    subst h
    have rank : F.row (tag g x) i = F.row (tag g y) j :=
      (info g x i).1.symm.trans ((congrArg Finset.card eq).trans (info g y j).1)
    have key : (splitKey g x).1 = (splitKey g y).1 := by simpa [tag] using col
    have level : i = j := by
      change F.row ⟨g,(splitKey g x).1⟩ i = F.row ⟨g,(splitKey g y).1⟩ j at rank
      rw [key] at rank
      exact (F.inc _).injective rank
    subst j
    change a ⟨g,(splitKey g x).1⟩ i (splitKey g x).2 =
      a ⟨g,(splitKey g y).1⟩ i (splitKey g y).2 at eq
    rw [key] at eq
    have val : (splitKey g x).2 = (splitKey g y).2 := inj _ _ eq
    rw [(splitKey g).injective (Prod.ext key val)]
  intro g x i j l
  apply lt_of_le_of_ne (mono (tag g x) (splitKey g x).2 l.le)
  intro eq
  have e := (info g x i).1.symm.trans ((congrArg Finset.card eq).trans (info g x j).1)
  exact (F.inc _ l).ne e

#print axioms stitch
end
end Slots
