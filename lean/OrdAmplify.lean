import OrdPromise

/-!
# Fixed-suffix decision and amplification by ordinal sums

This formalizes the reduction from bounded-poset weak dimension.
The computational hardness of that source problem is an external result.
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] [Fintype P] [Fintype Q]
variable {m r n : ℕ}

theorem cube_extend (le : m ≤ n) : Into (Cube m) (Cube n) := by
  let e : Fin m ↪ Fin n := ⟨Fin.castLE le,fun _ _ h => Fin.ext (congrArg (@Fin.val n) h)⟩
  exact ⟨Finset.map e,map_injective e,fun _ _ h => map_subset_map.mpr h⟩

theorem prefix_iff : pre P m ≤ r ↔ Into P (Target r m) := by
  refine ⟨fun le => ?_,pre_le⟩
  obtain ⟨f,i,h⟩ := pre_spec P m
  obtain ⟨g,j,u⟩ := cube_extend le
  refine ⟨fun x => (g (f x).1,(f x).2),?_,fun _ _ l => ⟨u (h l).1,(h l).2⟩⟩
  intro x y e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  exact i (Prod.ext (j a) b)

theorem prefix_certificate : pre P m ≤ r ↔ Fintype.card P - 1 ≤ r ∨
    (r < Fintype.card P - 1 ∧ Into P (Target r m)) := by
  constructor
  · intro h
    rcases le_or_gt (Fintype.card P - 1) r with l|l
    · exact .inl l
    exact .inr ⟨l,prefix_iff.mp h⟩
  rintro (l|⟨_,h⟩)
  · obtain ⟨f,hf⟩ := dim_spec (P := P)
    let z : T m := ⟨0,⟨0,bin_pos m 0⟩⟩
    have t : Into P (Target (dim P) m) :=
      ⟨fun x => (f x,z),fun _ _ e => hf.1 (congrArg Prod.fst e),fun _ _ l => ⟨hf.2 l,le_rfl⟩⟩
    exact (pre_le t).trans ((dim_lt_size P).trans l)
  exact pre_le h

def Ended (P : Type) [PartialOrder P] := ∃ x y : P, (∀ z, x ≤ z) ∧ ∀ z, z ≤ y

omit [Fintype P] [Fintype Q] in
theorem Ended.add (p : Ended P) (q : Ended Q) : Ended (P ⊕ₗ Q) := by
  obtain ⟨x,_,l,_⟩ := p
  obtain ⟨_,y,_,u⟩ := q
  refine ⟨toLex (.inl x),toLex (.inr y),?_,?_⟩
  · intro z
    obtain ⟨z|z,rfl⟩ := toLex.surjective z
    · exact Sum.Lex.inl (l z)
    exact Sum.Lex.sep _ _
  intro z
  obtain ⟨z|z,rfl⟩ := toLex.surjective z
  · exact Sum.Lex.sep _ _
  exact Sum.Lex.inr (u z)

theorem add_upper (P Q : Type) [PartialOrder P] [PartialOrder Q] [Fintype P] [Fintype Q] :
    dim (P ⊕ₗ Q) ≤ dim P + 1 + dim Q := by
  obtain ⟨f,hf⟩ := dim_spec (P := P)
  obtain ⟨g,hg⟩ := dim_spec (P := Q)
  let l (x : P) := join (f x,(∅ : Cube 1))
  let u : Cube (dim P + 1) := join (univ,(univ : Cube 1))
  have ne (x : P) : l x ≠ u := by
    intro e
    have a := congrArg Prod.snd (join_inj e)
    have h : (∅ : Cube 1) = univ := a
    have := congrArg Finset.card h
    simp at this
  let t : P ⊕ₗ Q → Cube (dim P+1+dim Q) := fun z =>
    match ofLex z with
    | .inl x => join (l x,∅)
    | .inr y => join (u,g y)
  refine dim_le ⟨t,?_,?_⟩
  · intro x y e
    obtain ⟨x|x,rfl⟩ := toLex.surjective x <;> obtain ⟨y|y,rfl⟩ := toLex.surjective y
    · have a := congrArg Prod.fst (join_inj e)
      have b := congrArg Prod.fst (join_inj a)
      rw [hf.1 b]
    · exact (ne x (congrArg Prod.fst (join_inj e))).elim
    · exact (ne y (congrArg Prod.fst (join_inj e.symm))).elim
    have a := congrArg Prod.snd (join_inj e)
    rw [hg.1 a]
  intro x y e
  obtain ⟨x|x,rfl⟩ := toLex.surjective x <;> obtain ⟨y|y,rfl⟩ := toLex.surjective y
  · exact join_mono ⟨join_mono ⟨hf.2 (Sum.Lex.inl_le_inl_iff.mp e),le_rfl⟩,le_rfl⟩
  · exact join_mono ⟨join_mono ⟨subset_univ _,empty_subset _⟩,empty_subset _⟩
  · exact (Sum.Lex.not_inr_le_inl e).elim
  exact join_mono ⟨le_rfl,hg.2 (Sum.Lex.inr_le_inr_iff.mp e)⟩

theorem add_dim (p : Ended P) (q : Ended Q) : dim (P ⊕ₗ Q) = dim P + 1 + dim Q := by
  refine le_antisymm (add_upper _ _) ?_
  obtain ⟨_,x,_,u⟩ := p
  obtain ⟨y,_,l,_⟩ := q
  obtain ⟨f,hf⟩ := dim_spec (P := P ⊕ₗ Q)
  let g : P → Cube (dim (P ⊕ₗ Q)) := fun z => f (toLex (.inl z))
  let h : Q → Cube (dim (P ⊕ₗ Q)) := fun z => f (toLex (.inr z))
  have g' : Weak g := ⟨fun _ _ e => Sum.inl.inj (toLex.injective (hf.1 e)),
    fun _ _ a => hf.2 (Sum.Lex.inl a)⟩
  have h' : Weak h := ⟨fun _ _ e => Sum.inr.inj (toLex.injective (hf.1 e)),
    fun _ _ a => hf.2 (Sum.Lex.inr a)⟩
  have b := interval_bound g' (fun _ => empty_subset _) (fun z => g'.2 (u z))
  rw [sdiff_empty] at b
  have c := interval_bound h' (fun z => h'.2 (l z)) (fun _ => subset_univ _)
  have eq := card_sdiff_add_card_eq_card (subset_univ (h y))
  rw [card_fin] at eq
  have cross : (g x).card < (h y).card := weak_card hf (Sum.Lex.inl_lt_inr x y)
  omega

structure Ordered where
  carrier : Type
  [ord : PartialOrder carrier]
  [fin : Fintype carrier]

attribute [instance] Ordered.ord Ordered.fin

def copies (P : Type) [PartialOrder P] [Fintype P] : ℕ → Ordered
  | 0 => @Ordered.mk P inferInstance inferInstance
  | s+1 => @Ordered.mk ((copies P s).carrier ⊕ₗ P) inferInstance inferInstance

theorem copies_spec (p : Ended P) (s : ℕ) :
    Ended (copies P s).carrier ∧
    Fintype.card (copies P s).carrier = (s+1)*Fintype.card P ∧
    dim (copies P s).carrier + 1 = (s+1)*(dim P+1) := by
  induction s with
  | zero => exact ⟨p,by change Fintype.card P = 1 * _; rw [one_mul],
      by change dim P+1 = 1 * _; rw [one_mul]⟩
  | succ s ih =>
    obtain ⟨l,c,d⟩ := ih
    refine ⟨l.add p,?_,?_⟩
    · change Fintype.card ((copies P s).carrier ⊕ₗ P) = _
      rw [Fintype.card_lex,Fintype.card_sum,c,Nat.succ_mul (s+1)]
    change dim ((copies P s).carrier ⊕ₗ P) + 1 = _
    rw [add_dim l p,d,Nat.succ_mul (s+1),Nat.add_assoc]

def amplify (P : Type) [PartialOrder P] [Fintype P] (m : ℕ) :=
  copies P (D (bin m)+1)

theorem amplification (p : Ended P) (m k : ℕ) :
    Fintype.card (amplify P m).carrier = (D (bin m)+2)*Fintype.card P ∧
    (dim P ≤ k ↔ pre (amplify P m).carrier m ≤ (D (bin m)+2)*(k+1)-1-m) := by
  obtain ⟨_,c,d⟩ := copies_spec p (D (bin m)+1)
  let s := D (bin m)+2
  let Q := (amplify P m).carrier
  change dim Q+1 = s*(dim P+1) at d
  have mD := D_lower (bin_pos m)
  have b : m ≤ dim Q := by
    have a : s ≤ s*(dim P+1) := by simpa using Nat.mul_le_mul_left s (show 1 ≤ dim P+1 by omega)
    unfold s at *
    omega
  refine ⟨c,?_⟩
  change dim P ≤ k ↔ pre Q m ≤ s*(k+1)-1-m
  constructor
  · intro h
    have l := Nat.mul_le_mul_left s (Nat.add_le_add_right h 1)
    have := pre_lower b
    omega
  intro h
  by_contra! l
  have u := Nat.mul_le_mul_left s (show k+1+1 ≤ dim P + 1 by omega)
  rw [Nat.mul_succ] at u
  have := pre_upper Q m
  unfold s at *
  omega

#print axioms prefix_certificate
#print axioms copies_spec
#print axioms amplification
end
end OrdRanks
