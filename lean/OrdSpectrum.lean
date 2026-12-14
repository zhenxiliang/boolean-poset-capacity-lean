import OrdValues

/-!
# Simultaneous padding by isolated vertices and the exact rank spectrum
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] [Fintype P] [Fintype Q]
variable {m N h d k : ℕ}

/-- The order inherited from P together with k new isolated points. -/
inductive Pad (P : Type) (k : ℕ)
| point (x : P)
| extra (i : Fin k)

namespace Pad

def rel : Pad P k → Pad P k → Prop
  | point x, point y => x ≤ y
  | extra i, extra j => i = j
  | _, _ => False

instance : PartialOrder (Pad P k) where
  le := rel
  le_refl x := by cases x <;> simp [rel]
  le_trans x y z h l := by
    cases x <;> cases y <;> cases z <;> simp only [rel] at * <;> first | contradiction | exact h.trans l
  le_antisymm x y h l := by
    cases x <;> cases y <;> simp only [rel] at * <;>
      first | contradiction | exact congrArg point (le_antisymm h l) | exact congrArg extra h

def equiv (P : Type) (k : ℕ) : Pad P k ≃ P ⊕ Fin k where
  toFun
    | point x => .inl x
    | extra i => .inr i
  invFun
    | .inl x => point x
    | .inr i => extra i
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Fintype (Pad P k) := Fintype.ofEquiv _ (equiv P k).symm

omit [PartialOrder P] in
@[simp] theorem card_pad : Fintype.card (Pad P k) = Fintype.card P + k := by
  rw [Fintype.card_congr (equiv P k),Fintype.card_sum,Fintype.card_fin]

omit [Fintype P] in
theorem core : Into P (Pad P k) := ⟨point,by intro x y e; cases e; rfl,fun _ _ h => h⟩

omit [Fintype P] in
theorem chain (c : HasChain P h) : HasChain (Pad P k) h := by
  obtain ⟨f,hf⟩ := c
  refine ⟨fun i => point (f i),?_⟩
  intro i j l
  have z := lt_iff_le_not_le.mp (hf l)
  exact lt_iff_le_not_le.mpr z

theorem extend (f : Into P Q) (v : Fintype.card P + k ≤ Fintype.card Q) :
    Into (Pad P k) Q := by
  obtain ⟨f,hi,hm⟩ := f
  let S := (univ.image f)ᶜ
  have c : Fintype.card (Fin k) ≤ Fintype.card S := by
    rw [Fintype.card_fin,Fintype.card_coe]
    unfold S
    rw [card_compl,card_image_of_injective _ hi,card_univ]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le c
  have ne (x : P) (i : Fin k) : f x ≠ (g i).val := fun e =>
    mem_compl.mp (g i).property (mem_image.mpr ⟨x,mem_univ _,e⟩)
  let u : Pad P k → Q
    | point x => f x
    | extra i => (g i).val
  refine ⟨u,?_,?_⟩
  · intro x y e
    cases x <;> cases y
    · exact congrArg point (hi e)
    · exact (ne _ _ e).elim
    · exact (ne _ _ e.symm).elim
    · exact congrArg extra (g.injective (Subtype.ext e))
  · intro x y l
    change rel x y at l
    cases x <;> cases y <;> simp only [rel] at l
    · exact hm l
    · rw [l]

theorem preserve_dim (v : Fintype.card P + k ≤ 2^(dim P)) :
    dim (Pad P k) = dim P := by
  refine le_antisymm ?_ (into_dim core)
  obtain ⟨f,hf⟩ := dim_spec (P := P)
  have u : Into P (Cube (dim P)) := ⟨f,hf.1,hf.2⟩
  obtain ⟨g,gi,gm⟩ := extend u (k := k) (by simpa [Cube,Fintype.card_finset] using v)
  exact dim_le ⟨g,gi,gm⟩

end Pad

def Realized (N m d : ℕ) := ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
    Fintype.card P = N ∧ rho P = m ∧ dim P = d
def AtHeight (N m d : ℕ) := ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
    Fintype.card P = N ∧ rho P = m ∧ dim P = d ∧ Height P (m+1)

theorem realize (s : m+1 ≤ N) (v : N ≤ 2^m) (l : m ≤ d) (r : d ≤ G N m) :
    AtHeight N m d := by
  obtain ⟨a,p,b,u,e⟩ := profile_for_value s v l r
  let k := N - Fintype.card (K a)
  have c : Fintype.card (K a) + k = N := by unfold k; rw [card_K]; omega
  have f : Feasible (Pad (K a) k) m := feasible_iff.mpr
    (Pad.extend (feasible_iff.mp (K_feasible b)) (by rw [c,card_T]; exact v))
  obtain ⟨hc,hr⟩ := height_of_chain (Pad.chain (K_chain p)) f
  refine ⟨Pad (K a) k,inferInstance,inferInstance,Pad.card_pad.trans c,hr,?_,hc⟩
  have vol : Fintype.card (K a) + k ≤ 2^(dim (K a)) := by
    rw [c,dim_K p,e]
    exact v.trans (Nat.pow_le_pow_right (by decide) l)
  rw [Pad.preserve_dim vol,dim_K p,e]

theorem atHeight_realized (t : AtHeight N m d) : Realized N m d := by
  obtain ⟨P,u,o,c,l,r,_⟩ := t
  exact ⟨P,u,o,c,l,r⟩

theorem realized_bounds (pn : 0 < N) (t : Realized N m d) :
    m+1 ≤ N ∧ N ≤ 2^m ∧ m ≤ d ∧ d ≤ G N m := by
  obtain ⟨P,u,o,rfl,rfl,rfl⟩ := t
  obtain ⟨s,v,_,l,r⟩ := rank_bounds P pn
  exact ⟨s,v,l,r⟩

/-- Theorem 1. Every integer of the interval is achieved at height m+1,
and allowing arbitrary height does not enlarge the interval. -/
theorem spectrum (pn : 0 < N) :
    (Realized N m d ↔ AtHeight N m d) ∧
    (Realized N m d ↔ m+1 ≤ N ∧ N ≤ 2^m ∧ m ≤ d ∧ d ≤ G N m) := by
  have lift (u : m+1 ≤ N ∧ N ≤ 2^m ∧ m ≤ d ∧ d ≤ G N m) :=
    realize u.1 u.2.1 u.2.2.1 u.2.2.2
  exact ⟨⟨fun t => lift (realized_bounds pn t),atHeight_realized⟩,
    ⟨realized_bounds pn,fun u => atHeight_realized (lift u)⟩⟩

theorem lower_G (s : m+1 ≤ N) (v : N ≤ 2^m) : m ≤ G N m := by
  obtain ⟨a,⟨p,_,_⟩,e⟩ := G_spec s v
  exact (D_lower p).trans_eq e

/-- Sharp one-sided guarantee among all posets of size N and rank dimension m. -/
theorem sharp_error (s : m+1 ≤ N) (v : N ≤ 2^m) :
    IsLeast {k : ℕ | ∀ d, Realized N m d → d ≤ m+k} (G N m - m) := by
  constructor
  · intro d t
    have := (realized_bounds (by omega) t).2.2.2
    omega
  · intro k hk
    have e := hk _ (atHeight_realized (realize s v (lower_G s v) le_rfl))
    omega

theorem minimax_error (s : m+1 ≤ N) (v : N ≤ 2^m) :
    IsLeast {k : ℕ | ∃ z : ℕ, ∀ d, Realized N m d → z ≤ d+k ∧ d ≤ z+k}
      ((G N m - m + 1) / 2) := by
  constructor
  · refine ⟨(G N m + m)/2,?_⟩
    intro d t
    obtain ⟨_,_,l,r⟩ := realized_bounds (by omega) t
    omega
  · rintro k ⟨z,hz⟩
    have l := (hz _ (atHeight_realized (realize s v le_rfl (lower_G s v)))).1
    have r := (hz _ (atHeight_realized (realize s v (lower_G s v) le_rfl))).2
    omega

#print axioms spectrum
#print axioms sharp_error
#print axioms minimax_error
end
end OrdRanks
