import TenTracks
open BooleanExtensions Finset SymmetricChains
open scoped Classical
noncomputable section
namespace Slots
variable {N q : ℕ} {I : Type} [Fintype I] {l : I → ℕ}

def painted (z : Cube N → Option I) (i : I) (j : ℕ) :=
  univ.filter (fun X : Cube N => X.card = j ∧ z X = some i)

def reach (S T : Finset (Cube N)) := T.filter fun Y => ∃ X ∈ S, X ⊆ Y

def Defect (S T : Finset (Cube N)) (d : ℝ) : Prop :=
  ∀ U : Finset (Cube N), U ⊆ S → (U.card:ℝ) ≤ (reach U T).card + d

def Ready (F : Tracks I l N q) (z : Cube N → Option I)
    (d : ∀ i, Fin (l i) → ℝ) (count : I → ℕ) : Prop :=
  (∀ i j, 0 ≤ d i j) ∧
  (∀ i (j k : Fin (l i)), k.val = j.val+1 →
    Defect (painted z i (F.row i j)) (painted z i (F.row i k)) (d i j)) ∧
  ∀ i (h : 0 < l i), (count i:ℝ) + ∑ j, d i j ≤
    (painted z i (F.row i ⟨0,h⟩)).card

end Slots
