import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

/-!
# Weak embeddings and antichain extension
GPT、甄喜亮、胡涵

The finite interface theorem for arbitrary posets. An admissible label may
be comparable with a label at an incomparable vertex. The complement of the
fixed skeleton is an antichain. Its labels are assigned simultaneously.
-/
namespace BooleanExtensions
open Finset
open scoped Classical

variable {P : Type} [PartialOrder P] {n : ℕ}
abbrev Cube (n : ℕ) := Finset (Fin n)

def Weak (f : P → Cube n) : Prop :=
  Function.Injective f ∧ ∀ ⦃x y⦄, x ≤ y → f x ⊆ f y

def Separates (U : Fin n → Set P) : Prop :=
  (∀ i x y, x ≤ y → x ∈ U i → y ∈ U i) ∧
  ∀ x y, (∀ i, x ∈ U i ↔ y ∈ U i) → x = y

theorem weak_iff_separates :
    (∃ f : P → Cube n, Weak f) ↔ ∃ U : Fin n → Set P, Separates U := by
  classical
  constructor
  · rintro ⟨f, inj, mono⟩
    refine ⟨fun i => {x | i ∈ f x}, ?_, ?_⟩
    · intro i x y h hi
      exact mono h hi
    · intro x y h
      exact inj (Finset.ext h)
  · rintro ⟨U, up, sep⟩
    let f := fun x => (univ : Finset (Fin n)).filter (fun i => x ∈ U i)
    have mem (x : P) (i : Fin n) : i ∈ f x ↔ x ∈ U i := by simp [f]
    refine ⟨f, ?_, ?_⟩
    · intro x y h
      exact sep x y (fun i => (mem x i).symm.trans (h ▸ mem y i : i ∈ f x ↔ y ∈ U i))
    · intro x y h i hi
      exact (mem y i).mpr (up i x y h ((mem x i).mp hi))

variable (A : Set P) (g : P → Cube n)

def Independent : Prop := ∀ ⦃x y⦄, x ∈ A → y ∈ A → x ≤ y → x = y

def OnSkeleton : Prop :=
  (∀ ⦃x y⦄, x ∉ A → y ∉ A → g x = g y → x = y) ∧
  ∀ ⦃x y⦄, x ∉ A → y ∉ A → x ≤ y → g x ⊆ g y

def Fits (x : P) (B : Cube n) : Prop :=
  ∀ y, y ∉ A → (y ≤ x → g y ⊆ B) ∧ (x ≤ y → B ⊆ g y)

noncomputable def choices (x : A) : Finset (Cube n) :=
  univ.filter fun B => Fits A g x B ∧ ∀ y, y ∉ A → g y ≠ B

theorem mem_choices (x : A) (B : Cube n) :
    B ∈ choices A g x ↔ Fits A g x B ∧ ∀ y, y ∉ A → g y ≠ B := by
  simp [choices]

def Extends : Prop :=
  ∃ f : P → Cube n, Weak f ∧ ∀ x, x ∉ A → f x = g x

/-- Exact criterion for extending arbitrary fixed labels across an antichain. -/
theorem extension_iff [Finite P] (ha : Independent A) :
    Extends A g ↔ OnSkeleton A g ∧
      ∀ J : Finset A, J.card ≤ (J.biUnion (choices A g)).card := by
  classical
  rw [Finset.all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · rintro ⟨f, ⟨inj, mono⟩, eq⟩
    refine ⟨⟨?_, ?_⟩, fun x => f x, ?_, ?_⟩
    · intro x y hx hy h
      apply inj
      rw [eq x hx, eq y hy, h]
    · intro x y hx hy h
      rw [← eq x hx, ← eq y hy]
      exact mono h
    · intro x y e
      exact Subtype.ext (inj e)
    · intro x
      apply (mem_choices A g _ _).mpr
      constructor
      · intro y hy
        rw [← eq y hy]
        exact ⟨fun h => mono h, fun h => mono h⟩
      · intro y hy e
        have h := inj ((eq y hy).trans e)
        exact hy (h.symm ▸ x.property)
  · rintro ⟨⟨ginj,gmono⟩, t, tinj, ht⟩
    have spec (x : A) := (mem_choices A g _ _).mp (ht x)
    let f : P → Cube n := fun x => if h : x ∈ A then t ⟨x,h⟩ else g x
    have inside (x : P) (h : x ∈ A) : f x = t ⟨x,h⟩ := dif_pos h
    have outside (x : P) (h : x ∉ A) : f x = g x := dif_neg h
    refine ⟨f, ⟨?_, ?_⟩, outside⟩
    · intro x y h
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · rw [inside x hx,inside y hy] at h
        exact congrArg Subtype.val (tinj h)
      · rw [inside x hx,outside y hy] at h
        exact ((spec ⟨x,hx⟩).2 y hy h.symm).elim
      · rw [outside x hx,inside y hy] at h
        exact ((spec ⟨y,hy⟩).2 x hx h).elim
      · rw [outside x hx,outside y hy] at h
        exact ginj hx hy h
    · intro x y h
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · rw [ha hx hy h]
      · rw [inside x hx,outside y hy]
        exact ((spec ⟨x,hx⟩).1 y hy).2 h
      · rw [outside x hx,inside y hy]
        exact ((spec ⟨y,hy⟩).1 x hx).1 h
      · rw [outside x hx,outside y hy]
        exact gmono hx hy h

#print axioms weak_iff_separates
#print axioms extension_iff

/-! ## Projection to the fixed part and freeing all remaining coordinates -/

def Same (K : Cube n) (B C : Cube n) : Prop := ∀ i ∈ K, i ∈ B ↔ i ∈ C

def Distinguishes (S : Finset P) (K : Cube n) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Same K (g x) (g y) → x = y

omit [PartialOrder P] in
theorem small_key (S : Finset P)
    (inj : ∀ x ∈ S, ∀ y ∈ S, g x = g y → x = y) :
    ∃ K : Cube n, K.card ≤ S.card - 1 ∧ Distinguishes g S K := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp [Distinguishes]⟩
  | @insert a S ha ih =>
    have sub (x : P) (hx : x ∈ S) : x ∈ insert a S := mem_insert_of_mem hx
    obtain ⟨K, size, sep⟩ := ih (fun x hx y hy => inj x (sub _ hx) y (sub _ hy))
    have step (L : Cube n) (inc : K ⊆ L)
        (fresh : ∀ x ∈ S, Same L (g a) (g x) → False) :
        Distinguishes g (insert a S) L := by
      intro x hx y hy h
      rcases mem_insert.mp hx with ex | hxx <;> rcases mem_insert.mp hy with ey | hyy
      · exact ex.trans ey.symm
      · subst x; exact (fresh y hyy h).elim
      · subst y; exact (fresh x hxx (fun i hi => (h i hi).symm)).elim
      · exact sep x hxx y hyy (fun i hi => h i (inc hi))
    rw [card_insert_of_not_mem ha]
    by_cases hit : ∃ x ∈ S, Same K (g a) (g x)
    · obtain ⟨x,hx,agree⟩ := hit
      have ne : g a ≠ g x := fun h => ha ((inj a (mem_insert_self _ _) x (sub _ hx) h).symm ▸ hx)
      have ex : ∃ i, ¬(i ∈ g a ↔ i ∈ g x) := by
        by_contra! h
        exact ne (Finset.ext h)
      obtain ⟨i,hi⟩ := ex
      refine ⟨insert i K, ?_, step _ (subset_insert _ _) ?_⟩
      · have pos := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
        have add := card_insert_le i K
        omega
      · intro y hy h
        have e : x = y := sep x hx y hy (fun k hk =>
          (agree k hk).symm.trans (h k (mem_insert_of_mem hk)))
        subst y
        exact hi (h i (mem_insert_self _ _))
    · exact ⟨K, by omega, step K (fun _ h => h) (fun x hx h => hit ⟨x,hx,h⟩)⟩

noncomputable def pad (K : Cube n) (x : P) : Cube n :=
  univ.filter fun i => if i ∈ K then i ∈ g x else ∃ a ∈ A, a ≤ x

theorem pad_iff (K : Cube n) (x : P) (i : Fin n) :
    i ∈ pad A g K x ↔ if i ∈ K then i ∈ g x else ∃ a ∈ A, a ≤ x := by
  simp [pad]

theorem pad_same (K : Cube n) (x : P) : Same K (g x) (pad A g K x) := by
  intro i hi
  simp [pad_iff, hi]

theorem fits_pad (ha : Independent A) (K : Cube n) (x : A) (B : Cube n) :
    Fits A (pad A g K) x B ↔
      ∀ y, y ∉ A → ∀ i ∈ K, (y ≤ x.val → i ∈ g y → i ∈ B) ∧
        (x.val ≤ y → i ∈ B → i ∈ g y) := by
  constructor
  · intro h y hy i hi
    exact ⟨fun hle hmem => (h y hy).1 hle ((pad_same A g K y i hi).mp hmem),
      fun hle hmem => (pad_same A g K y i hi).mpr ((h y hy).2 hle hmem)⟩
  · intro h y hy
    constructor
    · intro hle i hi
      by_cases hk : i ∈ K
      · exact (h y hy i hk).1 hle ((pad_same A g K y i hk).mpr hi)
      · rw [pad_iff,if_neg hk] at hi
        obtain ⟨a,ha',hay⟩ := hi
        have ax := ha ha' x.property (hay.trans hle)
        exact (hy ((le_antisymm hle (ax ▸ hay)).symm ▸ x.property)).elim
    · intro hle i hi
      rw [pad_iff]
      split
      · exact (h y hy i (by assumption)).2 hle hi
      · exact ⟨x.val,x.property,hle⟩

theorem pad_on (hg : OnSkeleton A g) (K : Cube n)
    (sep : ∀ x, x ∉ A → ∀ y, y ∉ A → Same K (g x) (g y) → x = y) :
    OnSkeleton A (pad A g K) := by
  constructor
  · intro x y hx hy e
    apply sep x hx y hy
    intro i hi
    have t := pad_same A g K x i hi
    rw [e] at t
    exact t.trans (pad_same A g K y i hi).symm
  · intro x y hx hy h i hi
    rw [pad_iff] at hi ⊢
    by_cases hk : i ∈ K
    · simp only [if_pos hk] at hi ⊢
      exact hg.2 hx hy h hi
    · simp only [if_neg hk] at hi ⊢
      obtain ⟨a,ha,hax⟩ := hi
      exact ⟨a,ha,hax.trans h⟩


variable [Fintype P]

noncomputable def skeleton : Finset P := univ.filter fun y => y ∉ A

omit [PartialOrder P] in
@[simp] theorem mem_sk (x : P) : x ∈ skeleton A ↔ x ∉ A := by simp [skeleton]

noncomputable def region (J : Finset A) : Finset (Cube n) :=
  univ.filter fun B => ∃ x ∈ J, Fits A g x B

@[simp] theorem mem_reg (J : Finset A) (B : Cube n) :
    B ∈ region A g J ↔ ∃ x ∈ J, Fits A g x B := by simp [region]

theorem subtract_occupied (J : Finset A) :
    J.biUnion (choices A g) = region A g J \ (skeleton A).image g := by
  classical
  ext B
  simp only [mem_biUnion,mem_choices,mem_sdiff,mem_reg,mem_image,mem_sk]
  constructor
  · rintro ⟨x,hx,h,e⟩
    exact ⟨⟨x,hx,h⟩,fun ⟨y,hy,eq⟩ => e y hy eq⟩
  · rintro ⟨⟨x,hx,h⟩,e⟩
    exact ⟨x,hx,h,fun y hy eq => e ⟨y,hy,eq⟩⟩

theorem count_hits (hg : OnSkeleton A g) (U : Finset (Cube n)) :
    (U ∩ (skeleton A).image g).card =
    ((skeleton A).filter (fun y => g y ∈ U)).card := by
  classical
  have e : U ∩ (skeleton A).image g =
      ((skeleton A).filter (fun y => g y ∈ U)).image g := by
    ext B
    simp only [mem_inter,mem_image,mem_filter]
    constructor
    · rintro ⟨h,y,hy,rfl⟩
      exact ⟨y,⟨hy,h⟩,rfl⟩
    · rintro ⟨y,⟨hy,h⟩,rfl⟩
      exact ⟨h,y,hy,rfl⟩
  rw [e]
  apply card_image_of_injOn
  intro x hx y hy eq
  exact hg.1 ((mem_sk _ _).mp (mem_filter.mp hx).1)
    ((mem_sk _ _).mp (mem_filter.mp hy).1) eq

/-- Projection cannot reduce the number of unused labels available to a request set.
The two occupied sets need not coincide; only their counts in the enlarged region do. -/
theorem capacity_mono (ha : Independent A) (hg : OnSkeleton A g) (K : Cube n)
    (hp : OnSkeleton A (pad A g K)) (J : Finset A) :
    (J.biUnion (choices A g)).card ≤ (J.biUnion (choices A (pad A g K))).card := by
  classical
  let U := region A (pad A g K) J
  have inc : region A g J ⊆ U := by
    intro B h
    obtain ⟨x,hx,f⟩ := (mem_reg _ _ _ _).mp h
    refine (mem_reg _ _ _ _).mpr ⟨x,hx,(fits_pad _ _ ha _ _ _).mpr ?_⟩
    intro y hy i _
    exact ⟨fun l t => (f y hy).1 l t,fun l t => (f y hy).2 l t⟩
  have same (z : P) : g z ∈ U ↔ pad A g K z ∈ U := by
    simp only [U,mem_reg,fits_pad A g ha K]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    apply forall_congr'
    intro y
    apply forall_congr'
    intro _
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [pad_same A g K z i hi]
  have hits : (U ∩ (skeleton A).image g).card =
      (U ∩ (skeleton A).image (pad A g K)).card := by
    rw [count_hits _ _ hg,count_hits _ _ hp]
    exact congrArg Finset.card (Finset.filter_congr (fun z _ => same z))
  rw [subtract_occupied,subtract_occupied]
  apply le_trans (b := (U \ (skeleton A).image g).card)
  · exact card_le_card (fun _ h => mem_sdiff.mpr ⟨inc (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)
  · have a := card_sdiff_add_card_inter U ((skeleton A).image g)
    have b := card_sdiff_add_card_inter U ((skeleton A).image (pad A g K))
    change _ ≤ (U \ (skeleton A).image (pad A g K)).card
    omega

/-- Small-key normal form. On the skeleton, every column outside K is the
same upper set. On the free antichain the coordinates need not agree. -/
theorem compressed_iff (ha : Independent A) :
    (∃ f : P → Cube n, Weak f) ↔
      ∃ (f : P → Cube n) (K : Cube n), Weak f ∧ K.card ≤ (skeleton A).card - 1 ∧
      ∀ y, y ∉ A → ∀ i, i ∉ K → (i ∈ f y ↔ ∃ a ∈ A, a ≤ y) := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    have e : Extends A f := ⟨f,hf,fun _ _ => rfl⟩
    obtain ⟨hf',hall⟩ := (extension_iff A f ha).mp e
    obtain ⟨K,size,sep⟩ := small_key f (skeleton A) (fun _ _ _ _ eq => hf.1 eq)
    have hp := pad_on A f hf' K (fun x hx y hy => sep x ((mem_sk _ _).mpr hx) y ((mem_sk _ _).mpr hy))
    have ep := (extension_iff A (pad A f K) ha).mpr
      ⟨hp, fun J => (hall J).trans (capacity_mono A f ha hf' K hp J)⟩
    obtain ⟨f',wf',fixed⟩ := ep
    refine ⟨f',K,wf',size,?_⟩
    intro y hy i hi
    rw [fixed y hy,pad_iff,if_neg hi]
  · rintro ⟨f,_,hf,_⟩
    exact ⟨f,hf⟩

#print axioms small_key
#print axioms capacity_mono
#print axioms compressed_iff

end BooleanExtensions
