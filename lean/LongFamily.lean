import LongCone
import RankCut

/-!
# Long-chain examples with an optional bottom chain and isolated outer points
GPT、甄喜亮、胡涵

The Boolean parameter distinguishes the original four-point example from
the version where u is below every old point. The only new points are a
chain of a skeleton points below the old poset and D singletons outside.
-/
namespace LongChains
open Finset Blocks BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {a k M D r h : ℕ} {base : Bool}

inductive V (a k M D : ℕ) (base : Bool) where
  | stem : Fin a → V a k M D base
  | u | v | p | q
  | row : RankCut.Row (2*k) M → V a k M D base
  | dot : Fin D → V a k M D base
deriving DecidableEq

abbrev P (a k M D : ℕ) := V a k M D true
abbrev Original (k M : ℕ) := V 0 k M 0 false

def enumV (a k M D : ℕ) (base : Bool) :
    (Fin a ⊕ (Bool × Bool) ⊕ (RankCut.Row (2*k) M ⊕ Fin D)) ≃ V a k M D base where
  toFun
    | .inl i => .stem i
    | .inr (.inl (false,false)) => .u
    | .inr (.inl (false,true)) => .v
    | .inr (.inl (true,false)) => .p
    | .inr (.inl (true,true)) => .q
    | .inr (.inr (.inl i)) => .row i
    | .inr (.inr (.inr i)) => .dot i
  invFun
    | .stem i => .inl i
    | .u => .inr (.inl (false,false))
    | .v => .inr (.inl (false,true))
    | .p => .inr (.inl (true,false))
    | .q => .inr (.inl (true,true))
    | .row i => .inr (.inr (.inl i))
    | .dot i => .inr (.inr (.inr i))
  left_inv := by
    rintro (i|(⟨_|_,_|_⟩|(i|i))) <;> rfl
  right_inv := by intro x; cases x <;> rfl

instance : Fintype (V a k M D base) := Fintype.ofEquiv _ (enumV a k M D base)
instance : Nonempty (V a k M D base) := ⟨.u⟩

@[simp] theorem card_V (a k M D : ℕ) (base : Bool) :
    Fintype.card (V a k M D base) = a + 4 + (2*k*M + D) := by
  rw [← Fintype.card_congr (enumV a k M D base)]
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,RankCut.Row,Fintype.card_fin]
  ring

def precedes : V a k M D base → V a k M D base → Prop
  | .stem i,.stem j => i ≤ j
  | .stem _,_ => True
  | .p,.q | .u,.v => True
  | .u,.p | .u,.q | .u,.dot _ => base = true
  | .u,.row i => base = true ∨ k ≤ i.2.val
  | .row i,.p | .row i,.q => i.2.val < k
  | .v,.row i => k ≤ i.2.val
  | .row i,.row j => i.1 = j.1 ∧ i.2 ≤ j.2
  | x,y => x = y

instance : PartialOrder (V a k M D base) where
  le := precedes
  le_refl := by intro x; cases x <;> simp [precedes]
  le_antisymm := by
    intro x y
    cases x <;> cases y <;> simp [precedes]
    · exact fun a b => le_antisymm a b
    · exact fun a b _ d => Prod.ext a (le_antisymm b d)
    · exact fun a _ => a
  le_trans := by
    intro x y z
    cases x <;> cases y <;> cases z <;> simp [precedes]
    all_goals first
      | exact fun a b c d => ⟨a.trans c,b.trans d⟩
      | exact fun a b => a.trans b
      | solve | intros; omega | tauto
      | rintro (h|h) <;> intros <;> first | exact h | exact .inl h | omega

def outside (a k M D : ℕ) (base : Bool) : Set (V a k M D base)
  | .row _ | .dot _ => True
  | _ => False

@[simp] theorem mem_outside (x : V a k M D base) :
    x ∈ outside a k M D base ↔ (match x with | .row _ | .dot _ => True | _ => False) := by
  cases x <;> rfl

def enumA (a k M D : ℕ) (base : Bool) :
    (RankCut.Row (2*k) M ⊕ Fin D) ≃ outside a k M D base where
  toFun
    | .inl i => ⟨.row i,trivial⟩
    | .inr j => ⟨.dot j,trivial⟩
  invFun
    | ⟨.row i,_⟩ => .inl i
    | ⟨.dot j,_⟩ => .inr j
    | ⟨.stem _,h⟩ | ⟨.p,h⟩ | ⟨.q,h⟩ | ⟨.u,h⟩ | ⟨.v,h⟩ => False.elim h
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨_|_|_|_|_|_|_,h⟩ <;> first | rfl | exact False.elim h

@[simp] theorem card_A (a k M D : ℕ) (base : Bool) :
    Fintype.card (outside a k M D base) = 2*k*M+D := by
  rw [← Fintype.card_congr (enumA a k M D base)]
  simp [RankCut.Row,mul_comm]

theorem skeleton_size (a k M D : ℕ) (base : Bool) :
    (skeleton (outside a k M D base)).card = a + 4 := by
  let A := outside a k M D base
  have t : Fintype.card A + (skeleton A).card = Fintype.card (V a k M D base) := by
    change Fintype.card {x : V a k M D base // x ∈ A} + _ = _
    rw [Fintype.card_subtype]
    exact (filter_card_add_filter_neg_card_eq_card (s := univ) (· ∈ A)).trans card_univ
  unfold A at t
  rw [card_A,card_V] at t
  omega

def idx (x : outside a k M D base) : Fin M ⊕ Fin D :=
  ((enumA a k M D base).symm x).map Prod.fst id

abbrev index (a k M D : ℕ) (base : Bool) := idx (a:=a) (k:=k) (M:=M) (D:=D) (base:=base)

theorem external (x : outside a k M D base) :
    (∃ i j, x = ⟨.row (i,j),trivial⟩) ∨ (∃ d, x = ⟨.dot d,trivial⟩) := by
  obtain ⟨⟨i,j⟩|d,rfl⟩ := (enumA a k M D base).surjective x
  · exact .inl ⟨i,j,rfl⟩
  · exact .inr ⟨d,rfl⟩

theorem components (a M D : ℕ) (base : Bool) (small : 2*k ≤ h) (pos : 1 ≤ h) :
    Decomposition (index a k M D base) h := by
  constructor
  · intro i
    letI : DecidableEq (Fin M ⊕ Fin D) := fun a b => Classical.propDecidable (a = b)
    change (univ.filter fun x : outside a k M D base => idx x = i).card ≤ h
    cases i with
    | inl i =>
      let f := fun j : Fin (2*k) => (⟨.row (i,j),trivial⟩ : outside a k M D base)
      have inc : (univ.filter fun x : outside a k M D base => idx x = .inl i) ⊆ univ.image f := by
        intro x hx
        have e := (mem_filter.mp hx).2
        rcases external x with ⟨u,j,rfl⟩|⟨d,rfl⟩
        · change Sum.inl u = Sum.inl (β:=Fin D) i at e
          cases e
          exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
        · cases e
      exact ((card_le_card inc).trans card_image_le).trans (by simpa)
    | inr i =>
      refine le_trans (card_le_one.mpr ?_) pos
      have only_one (x : outside a k M D base) (hx : idx x = .inr i) :
          x = ⟨.dot i,trivial⟩ := by
        rcases external x with ⟨u,j,rfl⟩|⟨d,rfl⟩
        · cases hx
        · change Sum.inr d = Sum.inr (α:=Fin M) i at hx
          cases hx
          rfl
      intro x hx y hy
      exact (only_one x (mem_filter.mp hx).2).trans (only_one y (mem_filter.mp hy).2).symm
  · intro x y h
    rcases external x with ⟨i,j,rfl⟩|⟨d,rfl⟩ <;>
      rcases external y with ⟨i',j',rfl⟩|⟨d',rfl⟩ <;>
      change precedes _ _ at h <;> simp [precedes] at h
    · cases h.1; rfl
    · cases h; rfl
  · intro x y z h t
    rcases external x with ⟨i,j,rfl⟩|⟨d,rfl⟩ <;>
      rcases external y with ⟨i',j',rfl⟩|⟨d',rfl⟩ <;>
      change precedes _ _ at h t <;> cases z <;> simp [precedes] at *

#print axioms components
#print axioms card_V
#print axioms skeleton_size
end
end LongChains
