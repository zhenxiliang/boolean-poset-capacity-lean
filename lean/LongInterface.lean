import LongMaximum

/-! The finite-rank packing statement used by the continuous argument. -/
namespace LongChains.Critical
open Finset Real SymmetricChains Filter BooleanExtensions
open scoped Topology Classical
noncomputable section

def Boxes (L : ℕ) (b : Fin L → ℝ) (w : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ R : Fin L → Finset ℕ,
    (Pairwise fun i j => Disjoint (R i) (R j)) ∧
    ∀ i, w*√(N:ℝ) ≤ (R i).card ∧
      ∀ j ∈ R i, N/4 ≤ j ∧ j+N/4 ≤ N ∧ b i*(width N:ℝ) ≤ N.choose j

def Packed {G : Type} (p : G → ℝ) (len : ℕ → G → ℕ) (N : ℕ) : Prop :=
  ∃ f : (Σ g, Fin ⌊p g * (width N:ℝ)⌋₊ × Fin (len N g)) → Cube N,
    Function.Injective f ∧ ∀ g i, StrictMono fun j => f ⟨g,i,j⟩

def DiscreteClaim : Prop :=
  ∀ {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    (p D : G → ℝ) (len : ℕ → G → ℕ)
    (_lp : ∀ g, 0 < p g) (_ld : ∀ g, 0 < D g)
    (_ht : ∀ g, Tendsto (fun N => (len N g:ℝ)/√(N:ℝ)) atTop (𝓝 (D g)))
    (L : ℕ) (b : Fin L → ℝ) (w : ℝ)
    (_bp : ∀ i, 0 < b i) (_wp : 0 < w)
    (_cuts : ∀ S : Finset G, S.Nonempty →
      ∑ g ∈ S, p g * D g < ∑ i, w * min (b i) (∑ g ∈ S, p g))
    (_boxes : Boxes L b w),
    ∀ᶠ N in atTop, Packed p len N

end
end LongChains.Critical
