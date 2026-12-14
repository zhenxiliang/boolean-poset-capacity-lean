import BlocksPack

/-! The shortest optimal prefix in the attained capacity programme. -/

open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Blocks

variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I]
variable {A : Set P} (idx : A → I) {r b h : ℕ}

def OptAt (r : ℕ) : Prop :=
  r ≤ (skeleton A).card - 1 ∧
  ∃ (g : P → Cube r) (w : I → (P → Cube r) → ℝ) (L : ℝ),
    Feasible idx g w L ∧ Lambda idx = 2 ^ r * L

theorem opt_exists : ∃ r, OptAt idx r := attained idx

def rStar : ℕ := Nat.find (opt_exists idx)

theorem opt_star : OptAt idx (rStar idx) := Nat.find_spec (opt_exists idx)

theorem rStar_le (opt : OptAt idx r) : rStar idx ≤ r := Nat.find_min' (opt_exists idx) opt

theorem rStar_eq (opt : OptAt idx r) (lo : ∀ s, OptAt idx s → r ≤ s) :
    rStar idx = r := le_antisymm (rStar_le idx opt) (lo _ (opt_star idx))

theorem opt_load (opt : OptAt idx r) (cap : Lambda idx ≤ (2:ℝ)^(r+b)) :
    ∃ (g : P → Cube r) (w : I → (P → Cube r) → ℝ) (L : ℝ),
      Feasible idx g w L ∧ L ≤ (2:ℝ)^b := by
  obtain ⟨_,g,w,L,hf,he⟩ := opt
  rw [he,pow_add] at cap
  exact ⟨g,w,L,hf,le_of_mul_le_mul_left cap (by positivity)⟩

end Blocks
