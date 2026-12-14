import OrdSuffix

/-!
# Counting the different suffixes of an optimal product embedding
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {P Q : Type} [Fintype P] [PartialOrder P] [PartialOrder Q]
variable {m n r k : ℕ}

omit [PartialOrder P] [PartialOrder Q] in
theorem fiber_key {p : P → Cube r} {q : P → Q}
    (inj : Function.Injective (fun x => (p x,q x))) :
    ∃ S : Cube r, S.card + (univ.image q).card ≤ Fintype.card P ∧
      ∀ x y, q x = q y → Same S (p x) (p y) → x = y := by
  let F (z : Q) := univ.filter (fun x => q x = z)
  have per (z : Q) : ∃ S, S.card ≤ (F z).card - 1 ∧ Distinguishes p (F z) S := by
    refine small_key p _ ?_
    intro x hx y hy e
    exact inj (Prod.ext e ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  choose S hS sep using per
  let I := univ.image q
  refine ⟨I.biUnion S,?_,?_⟩
  · have tot : ∑ z ∈ I, (F z).card = Fintype.card P := by
      unfold F
      rw [sum_card_fiberwise_eq_card_filter univ I q]
      have h (x : P) : q x ∈ I := mem_image_of_mem _ (mem_univ _)
      simp [h]
    apply le_trans (Nat.add_le_add_right card_biUnion_le _)
    change (∑ z ∈ I, (S z).card) + I.card ≤ _
    have unit : I.card = ∑ _z ∈ I, 1 := by simp
    rw [unit,← sum_add_distrib,← tot]
    apply sum_le_sum
    intro z hz
    obtain ⟨x,hx,e⟩ := mem_image.mp hz
    have pos : 0 < (F z).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
    have := hS z
    omega
  intro x y e h
  apply sep (q x) x (mem_filter.mpr ⟨mem_univ _,rfl⟩) y (mem_filter.mpr ⟨mem_univ _,e.symm⟩)
  exact fun i hi => h i (mem_biUnion.mpr ⟨q x,mem_image_of_mem _ (mem_univ _),hi⟩)

theorem optimal_count {f : P → Target (pre P m) m} (i : Function.Injective f) (l : Monotone f) :
    pre P m + (univ.image (fun x => (f x).2)).card ≤ Fintype.card P := by
  obtain ⟨S,c,u⟩ := fiber_key (p := fun x => (f x).1) (q := fun x => (f x).2) i
  let e := fun a => KeyEquiv S (.inl a)
  let g : P → Target S.card m := fun x => (takeBits e (f x).1,(f x).2)
  have t : Into P (Target S.card m) := by
    refine ⟨g,?_,fun _ _ h => ⟨take_mono _ (l h).1,(l h).2⟩⟩
    intro x y h
    have eq := congrArg Prod.fst h
    change takeBits e (f x).1 = takeBits e (f y).1 at eq
    have ok := congrArg Prod.snd h
    apply u x y ok
    intro j hj
    obtain ⟨a,rfl⟩ := key_hits S j hj
    rw [← take_mem e (f x).1 a,eq,take_mem]
  exact (Nat.add_le_add_right (pre_le t) _).trans c

def limitN (N r m : ℕ) := min (N-r) (2^m)

theorem suffix_upper (s : pre P m + m + 1 ≤ Fintype.card P) :
    dim P ≤ pre P m + G (limitN (Fintype.card P) (pre P m) m) m := by
  obtain ⟨f,i,l⟩ := pre_spec P m
  let I := univ.image (fun x => (f x).2)
  have c : pre P m + I.card ≤ Fintype.card P := optimal_count i l
  have t : I.card ≤ 2^m := (card_le_univ I).trans_eq (card_T m)
  have q : Into P (Cube (pre P m) × I) := by
    let g : P → I := fun x => ⟨(f x).2,mem_image_of_mem _ (mem_univ x)⟩
    refine ⟨fun x => ((f x).1,g x),?_,fun _ _ h => ⟨(l h).1,(l h).2⟩⟩
    intro x y e
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    exact i (Prod.ext a (congrArg Subtype.val b))
  have fit : Feasible I m := feasible_iff.mpr
    ⟨Subtype.val,Subtype.val_injective,fun _ _ h => h⟩
  refine (join_bound q).trans (Nat.add_le_add_left ?_ _)
  have a : Fintype.card I = I.card := Fintype.card_coe _
  have b : m+1 ≤ 2^m := Nat.lt_two_pow_self
  unfold limitN
  by_cases h : m+1 ≤ Fintype.card I
  · exact (dim_le_G fit h).trans (G_mono h (by omega) (by omega))
  exact (dim_lt_size I).trans ((show Fintype.card I - 1 ≤ m from by omega).trans
    (lower_G (by omega) (by omega)))

#print axioms suffix_upper
end
end OrdRanks
