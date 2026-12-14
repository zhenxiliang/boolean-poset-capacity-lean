import TenColor

/-! Dyadic classes, the actual integer loss and its pointwise upper bound. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Blocks
set_option maxHeartbeats 1300000

variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I]
variable {A : Set P} {idx : A → I} {r b h d : ℕ} {full : Bool}

/-- At positive bit count the two inequalities say exactly that the ceiling
of the base-two logarithm is r+b. The zero case uses the universal volume floor. -/
def Losses (full : Bool) (r b h : ℕ) : Set ℕ :=
  {d | ∃ (P I : Type) (_ : PartialOrder P) (_ : Fintype P) (_ : Fintype I)
          (_ : Nonempty P) (A : Set P) (idx : A → I),
      Decomposition idx h ∧ rStar idx = r ∧ Lambda idx ≤ (2:ℝ)^(r+b) ∧
      (0 < r+b → (2:ℝ)^(r+b-1) < Lambda idx) ∧
      (full = true → Lambda idx = (2:ℝ)^(r+b)) ∧
      d = dim P - (r+b)}

theorem full_loss [Nonempty P] (hd : Decomposition idx h) (star : rStar idx = r)
    (eq : Lambda idx = (2:ℝ)^(r+b)) (full : Bool) :
    dim P - (r+b) ∈ Losses full r b h := by
  refine ⟨P,I,_,_,_,‹Nonempty P›,A,idx,hd,star,eq.le,?_,fun _ => eq,rfl⟩
  intro hp
  rw [eq]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

def effective (r b h : ℕ) := min h (2^(r+b))

def worst (full : Bool) (r b h : ℕ) := sSup (Losses full r b h)

theorem truncate_size (hd : Decomposition idx h)
    (cap : Lambda idx ≤ (2:ℝ)^(r+b)) : Decomposition idx (effective r b h) := by
  refine ⟨?_,hd.component,hd.clean⟩
  intro i
  refine le_min (hd.small i) ((card_le_univ _).trans ?_)
  have le := (sandwich idx).1.trans cap
  have sub : Fintype.card A ≤ Fintype.card P :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  exact sub.trans (by exact_mod_cast le)

theorem loss_bound (hh : 1 ≤ h) (mem : d ∈ Losses full r b h) :
    d ≤ effective r b h + 2 * Nat.clog 2 (effective r b h) + 2 := by
  obtain ⟨P,I,po,fp,fi,ne,A,i,hd,hs,cap,_,_,eq⟩ := mem
  have op := opt_star i
  rw [hs] at op
  have h1 : 1 ≤ effective r b h := le_min hh (Nat.one_le_pow _ _ (by decide))
  have bnd := dim_colour_simple i (truncate_size hd cap) h1 op cap
  omega

theorem losses_bdd (full : Bool) (r b : ℕ) (hh : 1 ≤ h) :
    BddAbove (Losses full r b h) := ⟨_,fun _ hmem => loss_bound hh hmem⟩

theorem le_worst (hh : 1 ≤ h) (mem : d ∈ Losses full r b h) :
    d ≤ worst full r b h := le_csSup (losses_bdd _ _ _ hh) mem

theorem one_loss (mem : d ∈ Losses full r b 1) : d = 0 := by
  obtain ⟨P,I,po,fp,fi,ne,A,i,hd,hs,cap,_,_,eq⟩ := mem
  have op := opt_star i
  rw [hs] at op
  have bound := one_exact i hd op cap
  omega

end Blocks
