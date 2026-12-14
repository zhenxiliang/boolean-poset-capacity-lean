import Dimension
import FourChains
import SharpMiddle

/-!
# The four-point components as an actual finite poset

The relation below lists the transitive closure. The two skeleton
chains are p < q and r < s. A row consists of two vertices on one side
of a component. Each lower row lies below p, each upper row above s.
-/
namespace FourChains
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {N M : ℕ}

inductive V (M : ℕ) where
  | p | q | r | s
  | x : Row M → V M
  | y : Row M → V M
deriving DecidableEq

def enumV (M : ℕ) : ((Bool × Bool) ⊕ (Bool × Row M)) ≃ V M where
  toFun
    | .inl (false,false) => .p
    | .inl (false,true) => .q
    | .inl (true,false) => .r
    | .inl (true,true) => .s
    | .inr (false,i) => .x i
    | .inr (true,i) => .y i
  invFun
    | .p => .inl (false,false)
    | .q => .inl (false,true)
    | .r => .inl (true,false)
    | .s => .inl (true,true)
    | .x i => .inr (false,i)
    | .y i => .inr (true,i)
  left_inv := by
    rintro (⟨_|_,_|_⟩|⟨_|_,i⟩) <;> rfl
  right_inv := by intro v; cases v <;> rfl

instance : Fintype (V M) := Fintype.ofEquiv _ (enumV M)

@[simp] theorem card_V (M : ℕ) : Fintype.card (V M) = 4*M + 4 := by
  rw [← Fintype.card_congr (enumV M)]
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Row,Fintype.card_fin]
  omega

def precedes : V M → V M → Prop
  | .p,.q | .r,.s => True
  | .x _,.p | .x _,.q | .r,.y _ | .s,.y _ => True
  | .x i,.x j | .y i,.y j => i.1 = j.1 ∧ i.2 ≤ j.2
  | .x i,.y j => i.1 = j.1
  | a,b => a = b

instance : PartialOrder (V M) where
  le := precedes
  le_refl := by intro x; cases x <;> simp [precedes]
  le_antisymm := by
    intro x y
    cases x <;> cases y <;> simp [precedes] <;>
      exact fun a b c d => Prod.ext a (le_antisymm b d)
  le_trans := by
    intro x y z
    cases x <;> cases y <;> cases z <;> simp [precedes]
    · exact fun a b c d => ⟨a.trans c,b.trans d⟩
    · exact fun a _ c => a.trans c
    · exact fun a c _ => a.trans c
    · exact fun a b c d => ⟨a.trans c,b.trans d⟩

theorem volume {n : ℕ} (h : BooleanExtensions.Admits (V M) n) : 4*M + 4 ≤ 2^n := by
  obtain ⟨f,hf⟩ := h
  simpa [BooleanExtensions.Cube] using Fintype.card_le_of_injective f hf.1

/-- Every injective order-preserving labelling gives a system for the rank cut. -/
def toSystem (f : V M → Cube N) (hf : BooleanExtensions.Weak f) : System N M := by
  have lt (u v) (h : precedes u v) (ne : u ≠ v) : f u ⊂ f v :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hf.2 h,fun e => ne (hf.1 e)⟩
  refine {
    p := f .p, q := f .q, r := f .r, s := f .s,
    x := fun i => f (.x i), y := fun i => f (.y i),
    pq := lt _ _ trivial (by simp), rs := lt _ _ trivial (by simp),
    xx := fun i => lt _ _ (by simp [precedes]) (by simp),
    xy := fun i => lt _ _ (by simp [precedes]) (by simp),
    yy := fun i => lt _ _ (by simp [precedes]) (by simp),
    xp := fun i => lt _ _ trivial (by simp), sy := fun i => lt _ _ trivial (by simp),
    xi := fun _ _ e => V.x.inj (hf.1 e), yi := fun _ _ e => V.y.inj (hf.1 e),
    diff := fun _ _ e => (by cases hf.1 e), xr := fun _ e => (by cases hf.1 e),
    yq := fun _ e => by cases hf.1 e }

/-- No condition on the middle binomial coefficient remains. -/
theorem upper_general (hN : 10 ≤ N) (h : BooleanExtensions.Admits (V M) (N+1)) :
    2*M + 2 + N.choose (N/2) ≤ 2^N := by
  obtain ⟨f,hf⟩ := h
  exact upper (toSystem f hf) (N/2) (by omega) (by omega) (SymmetricChains.middle_room N hN)

#print axioms card_V
#print axioms volume
#print axioms toSystem
#print axioms upper_general
end
end FourChains
