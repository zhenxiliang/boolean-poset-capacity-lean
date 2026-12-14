import TenBoxes
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Boxes
set_option maxHeartbeats 1300000
variable {d D b t n : ℕ}
abbrev Pair (b : ℕ) := Bool × Fin b

def cat (X : Cube d) (Y : Cube n) : Cube (d+n) :=
  (BooleanExtensions.split (Fintype.equivOfCardEq (α:=Fin d ⊕ Fin n) (by simp))).symm (X,Y)

@[simp] theorem cat_inj {X X' : Cube d} {Y Y' : Cube n} :
    cat X Y = cat X' Y' ↔ X = X' ∧ Y = Y' := by
  simp only [cat,Equiv.apply_eq_iff_eq,Prod.mk.injEq]

@[simp] theorem cat_le {X X' : Cube d} {Y Y' : Cube n} :
    cat X Y ⊆ cat X' Y' ↔ X ⊆ X' ∧ Y ⊆ Y' := by
  let e : Fin d ⊕ Fin n ≃ Fin (d+n) := Fintype.equivOfCardEq (by simp)
  rw [split_le e]
  simp only [cat,show (Fintype.equivOfCardEq (α:=Fin d ⊕ Fin n) (β:=Fin (d+n))
    (by simp)) = e from rfl,Equiv.apply_symm_apply]

def side (x : Bool) (u : Cube d) : Cube (1+(d+d)) :=
  if x then cat (univ : Cube 1) (cat (univ : Cube d) u)
  else cat (∅ : Cube 1) (cat u (∅ : Cube d))

theorem side_le (u v : Cube d) : side false u ⊆ side true v := by simp [side]
theorem side_eq (s t : Bool) (u v : Cube d) :
    side s u = side t v → s=t ∧ u=v := by
  cases s <;> cases t <;> simp [side,eq_comm] <;> intro h <;> have := congrArg Finset.card h <;> simp at this

def mid (v : Cube t) := cat (if v = ∅ then (univ:Cube 1) else ∅) v

theorem interior (p : 1 ≤ t) (v : Cube t) : mid v ≠ ∅ ∧ mid v ≠ univ := by
  let e : Fin 1 ⊕ Fin t ≃ Fin (1+t) := Fintype.equivOfCardEq (by simp)
  have proj : BooleanExtensions.split e (mid v) = (if v=∅ then (univ:Cube 1) else ∅,v) :=
    Equiv.apply_symm_apply _ _
  have low : BooleanExtensions.split e ∅ = (∅,∅) := by
    apply Prod.ext <;> simp [BooleanExtensions.split,takeBits]
  have hi : BooleanExtensions.split e univ = (univ,univ) := by
    apply Prod.ext <;> simp [BooleanExtensions.split,takeBits]
  letI : Nonempty (Fin t) := ⟨⟨0,p⟩⟩
  constructor
  · intro eq
    rw [eq,low,Prod.mk.injEq] at proj
    have z := proj.1
    rw [← proj.2,if_pos rfl] at z
    exact univ_nonempty.ne_empty z.symm
  · intro eq
    rw [eq,hi,Prod.mk.injEq] at proj
    have z := proj.1
    rw [← proj.2,if_neg univ_nonempty.ne_empty] at z
    exact univ_nonempty.ne_empty z

structure Local (S : Finset (Pair b)) (D n : ℕ) where
  f : Cube D → Pair b → Cube n
  code : Cube D → Pair b → Cube D
  ord : ∀ z i j, f z (false,i) ⊆ f z (true,j)
  fixed : ∀ x ∈ S, ∀ z, f z x = f ∅ x
  sep : ∀ x ∈ S, ∀ y ∈ S, f ∅ x = f ∅ y → x = y
  fibre : ∀ z x w y, f z x = f w y → code z x = code w y → z = w ∧ x = y

def dimLocal (D d : ℕ) := (1+(d+d))+(1+(D-d))

theorem local_exists (S : Finset (Pair b)) (pb : b ≤ 2^D) (le : d ≤ D)
    (p : d = D ∨ S.card ≤ 2^d) : Nonempty (Local S D (dimLocal D d)) := by
  obtain ⟨h⟩ := Function.Embedding.nonempty_of_card_le
    (α:=Fin b) (β:=Cube D) (by simpa [Cube] using pb)
  by_cases e : d = D
  · subst d
    let f (x : Pair b) := cat (side x.1 (h x.2)) (∅ : Cube (1+(D-D)))
    have inj : Function.Injective f := by
      intro x y eq
      have u := side_eq _ _ _ _ (cat_inj.mp eq).1
      exact Prod.ext u.1 (h.injective u.2)
    exact ⟨fun _ => f,fun z _ => z,
      fun _ _ _ => cat_le.mpr ⟨side_le _ _,Subset.rfl⟩,
      fun _ _ _ => rfl,fun _ _ _ _ => @inj _ _,fun _ _ _ _ a c => ⟨c,inj a⟩⟩
  have t : 1 ≤ D-d := by omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (α:=↥S) (β:=Cube d)
    (by simpa [Cube] using (p.resolve_left e))
  let m (x : Pair b) := if a : x ∈ S then u ⟨x,a⟩ else ∅
  let far (s : Bool) : Cube (1+(D-d)) := if s then univ else ∅
  let π := BooleanExtensions.split (Fintype.equivOfCardEq
    (α:=Fin d ⊕ Fin (D-d)) (β:=Fin D) (by simp;omega))
  let marked (x : Pair b) := cat (side x.1 (m x)) (far x.1)
  let free (z : Cube D) (x : Pair b) := cat (side x.1 (π z).1) (mid (π z).2)
  let f (z : Cube D) (x : Pair b) := if x ∈ S then marked x else free z x
  let c (z : Cube D) (x : Pair b) := if x ∈ S then z else h x.2
  have inj (x) (hx : x ∈ S) (y) (hy : y ∈ S) (eq : marked x = marked y) : x = y := by
    have l := (side_eq _ _ _ _ (cat_inj.mp eq).1).2
    dsimp only [m] at l
    rw [dif_pos hx,dif_pos hy] at l
    exact congrArg Subtype.val (u.injective l)
  have no (x z y) : marked x ≠ free z y := by
    intro eq
    have l : far x.1 = mid (π z).2 := (cat_inj.mp eq).2
    unfold far at l
    split at l
    · exact (interior t _).2 l.symm
    · exact (interior t _).1 l.symm
  refine ⟨f,c,?_,?_,?_,?_⟩
  · intro z i j
    dsimp only [f]
    split <;> split <;> apply cat_le.mpr <;> exact ⟨side_le _ _,by simp [far]⟩
  · intro x hx z; simp [f,hx]
  · intro x hx y hy; simpa [f,hx,hy] using inj x hx y hy
  · intro z x w y eq he
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [f,c,hx,hy,if_true,if_false] at eq he
    · exact ⟨he,inj x hx y hy eq⟩
    · exact (no x w y eq).elim
    · exact (no y z x eq.symm).elim
    obtain ⟨l,r⟩ := cat_inj.mp eq
    have a := side_eq _ _ _ _ l
    exact ⟨π.injective (Prod.ext a.2 (cat_inj.mp r).2),Prod.ext a.1 (h.injective he)⟩

end Boxes
