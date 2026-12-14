import SharpFamily
import SharpChains

/-!
# Packing and extending the four-vertex components

A packing labels each component in two halves of a larger cube. The
suffixes in a half are distinct, and the two central suffixes agree.
Disjoint copies of a packing in one additional suffix coordinate handle
odd suffix dimension.
-/
namespace FourChains
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {N M : ℕ} {I : Type}

abbrev Suffix (N : ℕ) := Finset (Fin N)

/-- Put the distinguishing bit last. -/
def withBit (v : Bool × Suffix N) : Suffix (N+1) :=
  if v.1 then insert (Fin.last N) (v.2.map Fin.castSuccEmb) else v.2.map Fin.castSuccEmb

theorem last_out (X : Suffix N) : Fin.last N ∉ X.map Fin.castSuccEmb := by
  intro h
  obtain ⟨i,_,e⟩ := mem_map.mp h
  exact Fin.castSucc_ne_last _ e

theorem bit_injective : Function.Injective (withBit (N := N)) := by
  rintro ⟨b,X⟩ ⟨c,Y⟩ e
  have flag (b : Bool) (X : Suffix N) :
      Fin.last N ∈ withBit (b,X) ↔ b = true := by
    cases b <;> simp [withBit,last_out]
  have f : b = c := by
    have h := (flag b X).symm.trans (e ▸ flag c Y)
    cases b <;> cases c <;> simp_all
  have drop (b : Bool) (X : Suffix N) :
      (withBit (b,X)).erase (Fin.last N) = X.map Fin.castSuccEmb := by
    cases b <;> simp [withBit,erase_insert (last_out X),erase_eq_of_not_mem (last_out X)]
  have d := congrArg (fun Z => Z.erase (Fin.last N)) e
  dsimp only at d
  rw [drop,drop] at d
  exact Prod.ext f (map_injective _ d)

theorem bit_mono {v w : Bool × Suffix N} (b : v.1 ≤ w.1) (h : v.2 ⊆ w.2) :
    withBit v ⊆ withBit w := by
  have e : v.2.map Fin.castSuccEmb ⊆ w.2.map Fin.castSuccEmb := map_subset_map.mpr h
  unfold withBit
  split <;> split
  · exact insert_subset_insert _ e
  · exact (by have := Bool.le_iff_imp.mp b (by assumption); contradiction)
  · exact e.trans (subset_insert _ _)
  · exact e

theorem bit_inside (b : Bool) {X : Suffix N} (h : X ≠ ∅ ∧ X ≠ univ) :
    withBit (b,X) ≠ ∅ ∧ withBit (b,X) ≠ univ := by
  have a : X.card ≠ 0 := fun e => h.1 (card_eq_zero.mp e)
  have t := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,h.2⟩)
  rw [card_univ,Fintype.card_fin] at t
  have size : (withBit (b,X)).card = X.card + b.toNat := by
    cases b <;> simp [withBit,card_insert_of_not_mem (last_out X)]
  have : b.toNat ≤ 1 := by cases b <;> decide
  constructor
  · intro e; rw [e,card_empty] at size; omega
  · intro e; rw [e,card_univ,Fintype.card_fin] at size; omega

structure Packing (N : ℕ) (I : Type) where
  u : Bool → I × Bool → Suffix N
  inside : ∀ b i, u b i ≠ ∅ ∧ u b i ≠ univ
  rise : ∀ b i, u b (i,false) ⊂ u b (i,true)
  center : ∀ i, u false (i,true) = u true (i,false)
  unique : ∀ b, Function.Injective (u b)

def Packing.double (P : Packing N I) : Packing (N+1) (Bool × I) where
  u b i := withBit (i.1.1,P.u b (i.1.2,i.2))
  inside b i := bit_inside _ (P.inside _ _)
  rise b i := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨bit_mono le_rfl (P.rise b i.2).1,?_⟩
    intro e
    have h : (i.2,false) = (i.2,true) := P.unique b (congrArg Prod.snd (bit_injective e))
    cases h
  center i := by simp only [P.center]
  unique b := by
    rintro ⟨⟨a,i⟩,c⟩ ⟨⟨a',i'⟩,c'⟩ e
    have h := bit_injective e
    obtain ⟨rfl,d⟩ := Prod.mk.inj h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (P.unique b d)
    rfl

def Packing.raw (P : Packing N I) (f : Fin M ↪ I) : V M → Bool × Suffix N
  | .p => (false,univ)
  | .q => (true,univ)
  | .r => (false,∅)
  | .s => (true,∅)
  | .x i => (false,P.u false (f i.1,i.2))
  | .y i => (true,P.u true (f i.1,i.2))

theorem Packing.raw_injective (P : Packing N I) (hN : 0 < N) (f : Fin M ↪ I) :
    Function.Injective (P.raw f) := by
  have t : (univ : Suffix N) ≠ ∅ := by
    intro h
    have := congrArg Finset.card h
    simp only [card_univ,Fintype.card_fin,card_empty] at this
    omega
  have a (b i) := (P.inside b i).1
  have c (b i) := (P.inside b i).2
  have u (b) (i j : Row M) (h : P.u b (f i.1,i.2) = P.u b (f j.1,j.2)) : i = j := by
    obtain ⟨h1,h2⟩ := Prod.mk.inj (P.unique b h)
    exact Prod.ext (f.injective h1) h2
  intro x y
  cases x <;> cases y <;>
    simp [raw,t,Ne.symm t,a,c,fun b i => Ne.symm (a b i),fun b i => Ne.symm (c b i)] <;>
    exact u _ _ _

theorem Packing.raw_mono (P : Packing N I) (f : Fin M ↪ I)
    (x y : V M) (h : x ≤ y) :
    (P.raw f x).1 ≤ (P.raw f y).1 ∧ (P.raw f x).2 ⊆ (P.raw f y).2 := by
  have mono (b) (i : I) (a c : Bool) (hac : a ≤ c) : P.u b (i,a) ⊆ P.u b (i,c) := by
    cases a <;> cases c
    · exact Subset.rfl
    · exact (P.rise _ _).1
    · exact (Bool.noConfusion (Bool.le_iff_imp.mp hac rfl))
    · exact Subset.rfl
  change precedes x y at h
  cases x <;> cases y <;> simp [raw,precedes] at h ⊢
  · rename_i i j
    rw [h.1]
    exact mono _ _ _ _ h.2
  · rename_i i j
    rw [h]
    exact (mono false _ _ true (Bool.le_true _)).trans
      ((P.center _).symm ▸ mono true _ false _ (Bool.false_le _))
  · rw [h.1]
    exact mono _ _ _ _ h.2

theorem Packing.admits [Fintype I] (P : Packing N I) (hN : 0 < N)
    (hm : M ≤ Fintype.card I) : BooleanExtensions.Admits (V M) (N+1) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin M) ≤ Fintype.card I by simpa)
  refine ⟨withBit ∘ P.raw f,bit_injective.comp (P.raw_injective hN f),?_⟩
  intro x y h
  exact bit_mono (P.raw_mono f x y h).1 (P.raw_mono f x y h).2


/-- In a chain of length 2u+1, slot j uses (2j,2j+1) on the left and
(2j+1,2j+2) on the right. Slots on all chains are indexed simultaneously. -/
theorem even_packing (hN : 2 ≤ N) (even : N % 2 = 0) :
    ∃ (J : Type) (_instJ : Fintype J), Nonempty (Packing N J) ∧
      2 * Fintype.card J + 2 + N.choose (N/2) = 2^N := by
  obtain ⟨l,z,count,inside,rise,unique,parity⟩ := SymmetricChains.interior N hN
  let J := Σ i, Fin (l i / 2)
  have len (i) : l i = 2 * (l i / 2) + 1 := by
    have := (parity i).2
    omega
  let pos := fun (b : Bool) (a : J × Bool) =>
    2 * a.1.2.val + b.toNat + a.2.toNat
  have ok (b : Bool) (a : J × Bool) : pos b a < l a.1.1 := by
    have := len a.1.1
    have h := a.1.2.isLt
    have c : b.toNat ≤ 1 := by cases b <;> decide
    have d : a.2.toNat ≤ 1 := by cases a.2 <;> decide
    dsimp [pos]
    omega
  let u := fun (b : Bool) (a : J × Bool) => z a.1.1 (pos b a)
  have inj (b) : Function.Injective (u b) := by
    rintro ⟨⟨i,j⟩,c⟩ ⟨⟨i',j'⟩,c'⟩ e
    obtain ⟨rfl,q⟩ := unique _ _ _ _ (ok b _) (ok b _) e
    have eq : j.val = j'.val ∧ c = c' := by
      dsimp only [pos] at q
      cases c <;> cases c' <;> simp at q ⊢ <;> omega
    obtain ⟨h,rfl⟩ := eq
    obtain rfl := Fin.ext h
    rfl
  have P : Packing N J := {
    u := u
    inside := fun b a => inside _ _ (ok b a)
    rise := fun b a => rise _ _ _ (by simp [pos]) (ok b (a,true))
    center := fun a => by simp [u,pos]
    unique := inj
  }
  refine ⟨J,inferInstance,⟨P⟩,?_⟩
  have sum : ∑ i, l i = 2 * Fintype.card J + N.choose (N/2) := by
    rw [sum_congr rfl (fun i _ => len i)]
    simp [J,Fintype.card_sigma,two_mul,sum_add_distrib]
  omega

theorem even_lower (hN : 2 ≤ N) (even : N % 2 = 0)
    (size : 2*M + 2 + N.choose (N/2) ≤ 2^N) :
    BooleanExtensions.Admits (V M) (N+1) := by
  obtain ⟨J,instJ,⟨P⟩,count⟩ := even_packing hN even
  exact P.admits (by omega) (by omega)

theorem odd_lower (hN : 3 ≤ N) (odd : N % 2 = 1)
    (size : 2*M + 4 + 2 * (N-1).choose ((N-1)/2) ≤ 2^N) :
    BooleanExtensions.Admits (V M) (N+1) := by
  obtain ⟨J,instJ,⟨P⟩,count⟩ :=
    even_packing (N := N-1) (by omega) (by omega)
  have cap : M ≤ Fintype.card (Bool × J) := by
    rw [Fintype.card_prod,Fintype.card_bool]
    have : 2^N = 2^(N-1)*2 := by rw [← pow_succ,show N-1+1=N by omega]
    omega
  have h := P.double.admits (by omega) cap
  rwa [show N-1+1=N by omega] at h

#print axioms bit_injective
#print axioms Packing.double
#print axioms Packing.raw_injective
#print axioms Packing.admits
#print axioms even_packing
#print axioms even_lower
#print axioms odd_lower
end
end FourChains
