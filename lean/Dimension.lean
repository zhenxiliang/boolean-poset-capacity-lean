import Mathlib.Data.Nat.Log
import BooleanExtensions
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Exact dimension by antichain compression
GPT、甄喜亮、胡涵

We formulate logarithms and ceilings by the least integer power of two.
All inequalities below are exact, also for the empty poset or empty skeleton.
-/
namespace BooleanExtensions
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {P : Type} [PartialOrder P] [Fintype P] {n r t : ℕ}

def Admits (P : Type) [PartialOrder P] (n : ℕ) : Prop := ∃ f : P → Cube n, Weak f

theorem finite_code (P : Type) [PartialOrder P] [Fintype P] : ∃ n, Admits P n := by
  classical
  refine ⟨Fintype.card P, weak_iff_separates.mpr ⟨fun i => {x | (Fintype.equivFin P).symm i ≤ x},
    fun i _ _ h h' => le_trans h' h, ?_⟩⟩
  intro x y h
  have h' : ∀ z, z ≤ x ↔ z ≤ y := by
    intro z
    simpa using h (Fintype.equivFin P z)
  exact le_antisymm ((h' _).mp le_rfl) ((h' _).mpr le_rfl)

def dim (P : Type) [PartialOrder P] [Fintype P] := Nat.find (finite_code P)
theorem dim_spec : Admits P (dim P) := Nat.find_spec (finite_code P)
theorem dim_le (h : Admits P n) : dim P ≤ n := Nat.find_min' (finite_code P) h

def takeBits {α : Type} [Fintype α] (i : α → Fin n) (X : Cube n) : Finset α :=
  univ.filter fun a => i a ∈ X

@[simp] theorem take_mem {α : Type} [Fintype α] (i : α → Fin n) (X : Cube n) (a : α) :
    a ∈ takeBits i X ↔ i a ∈ X := by simp [takeBits]

theorem take_mono {α : Type} [Fintype α] (i : α → Fin n) {X Y : Cube n} (h : X ⊆ Y) :
    takeBits i X ⊆ takeBits i Y := by
  intro a ha
  exact (take_mem _ _ _).mpr (h ((take_mem _ _ _).mp ha))

def split (e : Fin r ⊕ Fin t ≃ Fin n) : Cube n ≃ (Cube r × Cube t) :=
  Equiv.ofBijective
    (fun X => (takeBits (fun a => e (.inl a)) X, takeBits (fun a => e (.inr a)) X)) (by
      rw [Fintype.bijective_iff_injective_and_card]
      constructor
      · intro X Y h
        have l := congrArg Prod.fst h
        have u := congrArg Prod.snd h
        dsimp only at l u
        ext i
        obtain ⟨a|b,rfl⟩ := e.surjective i
        · rw [← take_mem (fun a => e (.inl a)) X a,l,take_mem]
        · rw [← take_mem (fun a => e (.inr a)) X b,u,take_mem]
      · have h := Fintype.card_congr e
        simp only [Fintype.card_sum,Fintype.card_fin] at h
        simp only [Cube,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,←h,pow_add])

theorem split_le (e : Fin r ⊕ Fin t ≃ Fin n) (X Y : Cube n) :
    X ⊆ Y ↔ (split e X).1 ⊆ (split e Y).1 ∧ (split e X).2 ⊆ (split e Y).2 := by
  constructor
  · exact fun h => ⟨take_mono _ h,take_mono _ h⟩
  · rintro ⟨l,u⟩ i hi
    obtain ⟨a|b,rfl⟩ := e.surjective i
    · exact (take_mem (fun a => e (.inl a)) Y a).mp
        (l ((take_mem (fun a => e (.inl a)) X a).mpr hi))
    · exact (take_mem (fun a => e (.inr a)) Y b).mp
        (u ((take_mem (fun a => e (.inr a)) X b).mpr hi))

def KeyEquiv (K : Cube n) : Fin K.card ⊕ Fin (n-K.card) ≃ Fin n :=
  (Equiv.sumCongr K.equivFin.symm
    (Fintype.equivFinOfCardEq (α := {a : Fin n // a ∉ K}) (n := n-K.card) (by
      rw [Fintype.card_subtype_compl]; simp)).symm).trans (Equiv.sumCompl (· ∈ K))

theorem key_hits (K : Cube n) (i : Fin n) (hi : i ∈ K) :
    ∃ a, KeyEquiv K (.inl a) = i := by
  refine ⟨K.equivFin ⟨i,hi⟩, ?_⟩
  simp [KeyEquiv]

def hits (A : Set P) (g : P → Cube r) (J : Finset A) : ℕ :=
  ((skeleton A).filter (fun y => g y ∈ region A g J)).card

def Capacity (A : Set P) (g : P → Cube r) (t : ℕ) : Prop :=
  ∀ J : Finset A, J.card + hits A g J ≤ (region A g J).card * 2^t

theorem cap_zero (A : Set P) (g : P → Cube n) (hg : OnSkeleton A g) (ha : Independent A) :
    Extends A g ↔ Capacity A g 0 := by
  rw [extension_iff A g ha,and_iff_right hg]
  unfold Capacity hits
  apply forall_congr'
  intro J
  rw [subtract_occupied, ← count_hits _ _ hg,pow_zero,mul_one]
  have h := card_sdiff_add_card_inter (region A g J) ((skeleton A).image g)
  omega

theorem key_skeleton (A : Set P) (f : P → Cube n) (hf : Weak f)
    (K : Cube n) (hs : Distinguishes f (skeleton A) K) :
    OnSkeleton A (fun x => (split (KeyEquiv K) (f x)).1) := by
  refine ⟨?_,fun _ _ _ _ h => ((split_le _ _ _).mp (hf.2 h)).1⟩
  intro x y hx hy e
  apply hs x ((mem_sk _ _).mpr hx) y ((mem_sk _ _).mpr hy)
  intro i hi
  obtain ⟨a,rfl⟩ := key_hits K i hi
  let l := fun a => KeyEquiv K (.inl a)
  change takeBits l (f x) = takeBits l (f y) at e
  rw [← take_mem l (f x) a,e,take_mem]

/-- Simultaneous counting of the free rows and the already occupied prefixes. -/
theorem project_capacity (A : Set P) (e : Fin r ⊕ Fin t ≃ Fin n)
    (f : P → Cube n) (hf : Weak f) :
    Capacity A (fun x => (split e (f x)).1) t := by
  classical
  intro J
  let g := fun x => (split e (f x)).1
  let U := region A g J
  let B := (skeleton A).filter (fun y => g y ∈ U)
  let Y := J.image (fun a => a.val)
  have dis : Disjoint Y B := by
    apply disjoint_left.mpr
    intro x hx hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact ((mem_sk A a).mp (mem_filter.mp hb).1) a.property
  have inc : (Y ∪ B).image (fun x => split e (f x)) ⊆ U ×ˢ univ := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    rcases mem_union.mp hx with hy|hb
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      refine (mem_reg A g J _).mpr ⟨a,ha,?_⟩
      intro y _
      exact ⟨fun l => ((split_le _ _ _).mp (hf.2 l)).1,
        fun l => ((split_le _ _ _).mp (hf.2 l)).1⟩
    · exact (mem_filter.mp hb).2
  have inj : Function.Injective (fun x => split e (f x)) := (split e).injective.comp hf.1
  have z := card_le_card inc
  rw [card_image_of_injective _ inj,card_union_of_disjoint dis,
    card_product,card_univ,Fintype.card_finset,Fintype.card_fin] at z
  have yc : Y.card = J.card := card_image_of_injective _ Subtype.val_injective
  rw [yc] at z
  exact z

def tailBits (A : Set P) (x : P) (t : ℕ) : Cube t :=
  if ∃ a ∈ A, a ≤ x then univ else ∅

def liftCode (A : Set P) (g : P → Cube r) (e : Fin r ⊕ Fin t ≃ Fin n) (y : P) : Cube n :=
  (split e).symm (g y,tailBits A y t)

theorem lifted_skeleton (A : Set P) (g : P → Cube r) (hg : OnSkeleton A g)
    (e : Fin r ⊕ Fin t ≃ Fin n) : OnSkeleton A (liftCode A g e) := by
  classical
  constructor
  · intro x y hx hy h
    have h' := congrArg (fun Z => (split e Z).1) h
    simp only [liftCode,Equiv.apply_symm_apply] at h'
    exact hg.1 hx hy h'
  · intro x y hx hy h
    rw [split_le e]
    simp only [liftCode,Equiv.apply_symm_apply]
    refine ⟨hg.2 hx hy h, ?_⟩
    unfold tailBits
    split
    · rename_i ha
      obtain ⟨a,ha,hax⟩ := ha
      rw [if_pos (show ∃ a ∈ A, a ≤ y from ⟨a,ha,hax.trans h⟩)]
    · exact empty_subset _

theorem region_lift (A : Set P) (ha : Independent A) (g : P → Cube r)
    (e : Fin r ⊕ Fin t ≃ Fin n) (J : Finset A) (X : Cube n) :
    X ∈ region A (liftCode A g e) J ↔ (split e X).1 ∈ region A g J := by
  classical
  rw [mem_reg,mem_reg]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  constructor
  · intro h y hy
    have q := h y hy
    simp only [split_le e,liftCode,Equiv.apply_symm_apply] at q
    exact ⟨fun l => (q.1 l).1, fun l => (q.2 l).1⟩
  · intro h y hy
    simp only [split_le e,liftCode,Equiv.apply_symm_apply]
    constructor
    · intro l
      refine ⟨(h y hy).1 l, ?_⟩
      have none : ¬∃ x ∈ A, x ≤ y := by
        rintro ⟨x,hx,hxy⟩
        have z : x = a.val := ha hx a.property (hxy.trans l)
        subst x
        exact hy ((le_antisymm hxy l) ▸ a.property)
      rw [tailBits,if_neg none]
      exact empty_subset _
    · intro l
      refine ⟨(h y hy).2 l, ?_⟩
      rw [tailBits,if_pos (show ∃ x ∈ A, x ≤ y from ⟨a,a.property,l⟩)]
      exact subset_univ _

theorem lift_count (A : Set P) (ha : Independent A) (g : P → Cube r)
    (e : Fin r ⊕ Fin t ≃ Fin n) (J : Finset A) :
    (region A (liftCode A g e) J).card = (region A g J).card * 2^t ∧
    hits A (liftCode A g e) J = hits A g J := by
  classical
  constructor
  · have h : (region A (liftCode A g e) J).card =
        (region A g J ×ˢ (univ : Finset (Cube t))).card := by
      apply card_equiv (split e)
      intro X
      simp only [mem_product,mem_univ,and_true,region_lift A ha g e J X]
    rw [h,card_product,card_univ,Fintype.card_finset,Fintype.card_fin]
  · unfold hits
    apply congrArg Finset.card
    apply filter_congr
    intro y _
    rw [region_lift A ha g e]
    simp [liftCode]

theorem expand_capacity (A : Set P) (ha : Independent A) (g : P → Cube r)
    (hg : OnSkeleton A g) (h : Capacity A g t) : Admits P (r+t) := by
  classical
  let e : Fin r ⊕ Fin t ≃ Fin (r+t) := Fintype.equivOfCardEq (by simp)
  have ext : Extends A (liftCode A g e) := by
    apply (cap_zero A _ (lifted_skeleton A g hg e) ha).mpr
    intro J
    obtain ⟨c,b⟩ := lift_count A ha g e J
    rw [c,b,pow_zero,mul_one]
    exact h J
  obtain ⟨f,w,_⟩ := ext
  exact ⟨f,w⟩

theorem exact_capacity (A : Set P) (ha : Independent A) (n : ℕ) :
    Admits P n ↔ ∃ r t : ℕ, r ≤ (skeleton A).card - 1 ∧ n = r+t ∧
      ∃ g : P → Cube r, OnSkeleton A g ∧ Capacity A g t := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨K,q,h⟩ := small_key f (skeleton A) (fun _ _ _ _ e => hf.1 e)
    have kn := card_le_univ K
    rw [Fintype.card_fin] at kn
    exact ⟨K.card,n-K.card,q,by omega,_,key_skeleton A f hf K h,
      project_capacity A (KeyEquiv K) f hf⟩
  · rintro ⟨r,t,_,rfl,g,hg,h⟩
    exact expand_capacity A ha g hg h


/-- Each nonempty collection has a legal prefix, since a union of lower labels works. -/
theorem region_nonempty (A : Set P) (g : P → Cube r) (hg : OnSkeleton A g)
    (J : Finset A) (hJ : J.Nonempty) : 0 < (region A g J).card := by
  obtain ⟨a,ha⟩ := hJ
  let B := ((skeleton A).filter (fun y => y ≤ a.val)).biUnion g
  refine card_pos.mpr ⟨B,(mem_reg _ _ _ _).mpr ⟨a,ha,?_⟩⟩
  intro y hy
  constructor
  · intro h i hi
    exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨(mem_sk _ _).mpr hy,h⟩,hi⟩
  · intro h i hi
    obtain ⟨z,hz,hit⟩ := mem_biUnion.mp hi
    obtain ⟨hzk,hza⟩ := mem_filter.mp hz
    exact hg.2 ((mem_sk _ _).mp hzk) hy (hza.trans h) hit

def payload (A : Set P) (g : P → Cube r) (J : Finset A) :=
  Nat.clog 2 ((J.card + hits A g J + (region A g J).card - 1) / (region A g J).card)

def suffixCost (A : Set P) (g : P → Cube r) :=
  (univ : Finset (Finset A)).sup (payload A g)

theorem cost_le (A : Set P) (g : P → Cube r) (hg : OnSkeleton A g) (t : ℕ) :
    suffixCost A g ≤ t ↔ Capacity A g t := by
  unfold suffixCost Capacity
  rw [Finset.sup_le_iff]
  simp only [mem_univ,forall_const]
  apply forall_congr'
  intro J
  by_cases h : J.Nonempty
  · have p := region_nonempty A g hg J h
    unfold payload
    rw [← Nat.le_pow_iff_clog_le (by decide : 1 < 2),Nat.div_le_iff_le_mul p,
      Nat.mul_comm (2^t)]
    omega
  · have e : J = ∅ := not_nonempty_iff_eq_empty.mp h
    have v : region A g ∅ = ∅ := by ext Z; simp
    rw [e]
    simp [payload,hits,v,Nat.clog_of_right_le_one]

/-- Manuscript I (3). This is the minimum, not just a lower or upper estimate.
The inner maximum is written using finite sup and Nat.clog. -/
theorem minimax (A : Set P) (ha : Independent A) :
    IsLeast {m : ℕ | ∃ (r : ℕ) (g : P → Cube r), r ≤ (skeleton A).card - 1 ∧
      OnSkeleton A g ∧ m = r + suffixCost A g} (dim P) := by
  have attain (r) (g : P → Cube r) (hg : OnSkeleton A g) :
      dim P ≤ r + suffixCost A g :=
    dim_le (expand_capacity A ha g hg ((cost_le A g hg _).mp le_rfl))
  constructor
  · obtain ⟨r,t,q,e,g,hg,h⟩ := (exact_capacity A ha (dim P)).mp dim_spec
    have u := attain r g hg
    have v := (cost_le A g hg t).mpr h
    exact ⟨r,g,q,hg,by omega⟩
  · rintro m ⟨r,g,_,hg,rfl⟩
    exact attain r g hg

#print axioms finite_code
#print axioms cap_zero
#print axioms project_capacity
#print axioms lift_count
#print axioms exact_capacity
#print axioms cost_le
#print axioms minimax

end
end BooleanExtensions
