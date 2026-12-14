import LongLP
import OrdHeight

/-! Appendix A.3. Group each of the two halves of a long chain into
layers of width w. The carrier and all skeleton comparisons are unchanged.
The new order removes the comparisons within each layer. -/
namespace WideLayers
open LongChains BooleanExtensions Finset Blocks
open scoped Classical
noncomputable section
variable {t w M h : ℕ}

def Wide (t w M : ℕ) := Original (t*w) M
instance : Fintype (Wide t w M) := inferInstanceAs (Fintype (Original (t*w) M))
instance : Nonempty (Wide t w M) := inferInstanceAs (Nonempty (Original (t*w) M))

def old (x : Wide t w M) : Original (t*w) M := x
def extSet (t w M : ℕ) : Set (Wide t w M) := outside 0 (t*w) M 0 false
def index (t w M : ℕ) : extSet t w M → Fin M ⊕ Fin 0 := LongChains.index 0 (t*w) M 0 false

def level (x : Wide t w M) : ℕ :=
  match old x with
  | .row i => i.2.val / w
  | _ => 0

def rel (x y : Wide t w M) :=
  old x ≤ old y ∧ (x ∈ extSet t w M → y ∈ extSet t w M → x = y ∨ level x < level y)

private theorem between {x y z : Wide t w M}
    (hx : x ∈ extSet t w M) (hy : y ∈ extSet t w M)
    (xz : old x ≤ old z) (zy : old z ≤ old y) : z ∈ extSet t w M :=
  (components 0 M 0 false (k:=t*w) (Nat.le_succ _) (by omega)).clean ⟨x,hx⟩ ⟨y,hy⟩ z xz zy

instance : PartialOrder (Wide t w M) where
  le := rel
  le_refl x := ⟨le_rfl,fun _ _ => .inl rfl⟩
  le_antisymm x y h k := show old x = old y from le_antisymm h.1 k.1
  le_trans x y z h k := by
    refine ⟨h.1.trans k.1,fun hx hz => ?_⟩
    have hy := between hx hz h.1 k.1
    rcases h.2 hx hy with rfl|lt
    · exact k.2 hy hz
    rcases k.2 hy hz with rfl|lt'
    · exact Or.inr lt
    · exact Or.inr (lt.trans lt')

theorem decomposition (ht : 2 ≤ t) (hw : 2 ≤ w) (M : ℕ) :
    Decomposition (index t w M) (2*t*w) := by
  have q := components 0 M 0 false (k:=t*w) (show 2*(t*w) ≤ 2*t*w by rw [mul_assoc])
    (by have : 0 < t := by omega
        have : 0 < w := by omega
        exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  constructor
  · exact q.small
  · intro x y e
    exact q.component x y e.1
  · intro x y z a b
    exact q.clean x y z a.1 b.1

theorem lambda (t w M : ℕ) : Lambda (index t w M) = 2*(t:ℝ)*w*M+4 := by
  have e := exact_cost 0 (t*w) M 0 false
  obtain ⟨r,hr,g,p,L,hf,c⟩ := e
  have fe : Feasible (index t w M) (r:=r) g p L := by
    refine ⟨⟨hf.key.1,fun x y a b e => hf.key.2 a b e.1⟩,hf.prob,?_,hf.bound⟩
    intro i f h
    obtain ⟨mo,k⟩ := hf.valid i f h
    exact ⟨fun _ _ e => mo e.1,k⟩
  refine le_antisymm (Lambda_le _ ⟨r,hr,g,p,L,fe,?_⟩) ?_
  · rw [←c];push_cast;ring
  · have h := (sandwich (index t w M)).1
    have eq : Fintype.card (Wide t w M) = 0 + 4 + (2*(t*w)*M+0) :=
      card_V 0 (t*w) M 0 false
    rw [eq] at h
    push_cast at h
    linarith

theorem rows_height (_ht : 2 ≤ t) (hw : 2 ≤ w) (M : ℕ) :
    ¬OrdRanks.HasChain (extSet t w M) (2*t+1) := by
  rintro ⟨f,hf⟩
  have bound (x : extSet t w M) : level x.val < 2*t := by
    rcases external (a:=0) (k:=t*w) (M:=M) (D:=0) (base:=false) x with
      ⟨i,j,h⟩|⟨d,_⟩
    · have eq : old x.val = .row (i,j) := congrArg Subtype.val h
      unfold level
      rw [eq]
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < w)).mpr
      rw [mul_assoc]
      exact j.isLt
    · exact Fin.elim0 d
  let g := fun i => (⟨level (f i).val,bound _⟩ : Fin (2*t))
  have k : StrictMono g := by
    intro i j lt
    have z := hf lt
    have l : rel (f i).val (f j).val := z.le
    exact (l.2 (f i).property (f j).property).resolve_left (fun e => z.ne (Subtype.ext e))
  have q := Fintype.card_le_of_injective _ k.injective
  simp only [Fintype.card_fin] at q
  omega

end
end WideLayers
