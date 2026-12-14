import BlocksBounds

/-!
# Initial decomposition and local prefix columns

GPT、甄喜亮、胡涵
-/
namespace Blocks
open BooleanExtensions Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {P I : Type} [PartialOrder P] [Fintype P] {A : Set P} (idx : A → I)
variable {k h r : ℕ}

/-- Formula (1). Fibres of idx may be the connected components in the original
comparability graph after deleting the skeleton. It suffices that distinct
fibres are incomparable. The output keeps every surviving fibre intact. -/
theorem enlarge (size : (skeleton A).card ≤ k)
    (small : ∀ i, (univ.filter fun x : A => idx x = i).card ≤ h)
    (same : ∀ x y : A, x ≤ y → idx x = idx y) :
    ∃ (B : Set P) (sub : B ⊆ A),
      (skeleton B).card ≤ k * (h+1) ∧
      (∀ x y : A, idx x = idx y → x.val ∈ B → y.val ∈ B) ∧
      Decomposition (fun x : B => idx ⟨x.val,sub x.property⟩) h := by
  let bad := fun z : P => univ.filter fun x : A =>
    ∃ a b : A, a.val ≤ z ∧ z ≤ b.val ∧ idx x = idx a
  have cost (z : P) : (bad z).card ≤ h := by
    by_cases e : (bad z).Nonempty
    · obtain ⟨x,hx⟩ := e
      obtain ⟨a,b,_,hb,_⟩ := (mem_filter.mp hx).2
      refine le_trans (card_le_card ?_) (small (idx b))
      intro y hy
      obtain ⟨a',b',ha',_,e⟩ := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _,e.trans (same _ _ (ha'.trans hb))⟩
    · rw [not_nonempty_iff_eq_empty.mp e]; simp
  let cut := (skeleton A).biUnion bad
  let B := {x : P | ∃ hx : x ∈ A, (⟨x,hx⟩:A) ∉ cut}
  have sub : B ⊆ A := fun _ h => h.choose
  have keep (x : A) : x.val ∈ B ↔ x ∉ cut := by
    constructor
    · rintro ⟨_,e⟩
      exact e
    · exact fun e => ⟨x.property,e⟩
  have stable (x y : A) (e : idx x = idx y) (hx : x.val ∈ B) : y.val ∈ B := by
    apply (keep y).mpr
    intro hy
    obtain ⟨z,hz,hy'⟩ := mem_biUnion.mp hy
    obtain ⟨a,b,ha,hb,q⟩ := (mem_filter.mp hy').2
    exact (keep x).mp hx (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr
      ⟨mem_univ _,a,b,ha,hb,e.trans q⟩⟩)
  let lift : B → A := fun x => ⟨x.val,sub x.property⟩
  refine ⟨B,sub,?_,stable,?_,?_,?_⟩
  · have inc : skeleton B ⊆ skeleton A ∪ cut.image Subtype.val := by
      intro x hx
      by_cases p : x ∈ A
      · refine mem_union_right _ (mem_image.mpr ⟨⟨x,p⟩,?_,rfl⟩)
        exact of_not_not fun n => (mem_sk _ _).mp hx ⟨p,n⟩
      · exact mem_union_left _ ((mem_sk _ _).mpr p)
    have c : cut.card ≤ k*h := by
      refine card_biUnion_le.trans ((sum_le_sum fun z _ => cost z).trans ?_)
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ size
    have a := (card_le_card inc).trans (card_union_le _ _)
    have b : (cut.image Subtype.val).card ≤ k*h := card_image_le.trans c
    rw [Nat.mul_succ]
    omega
  · intro i
    apply le_trans _ (small i)
    apply card_le_card_of_injOn lift
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ e => Subtype.ext (congrArg (fun x : A => x.val) e)
  · intro x y e
    exact same (lift x) (lift y) e
  · intro x y z xz zy
    by_cases e : z ∈ A
    · exact stable (lift x) ⟨z,e⟩ (same _ _ xz) x.property
    · have hit : lift x ∈ cut := mem_biUnion.mpr
        ⟨z,(mem_sk _ _).mpr e,mem_filter.mpr ⟨mem_univ _,lift x,lift y,xz,zy,rfl⟩⟩
      exact ((keep (lift x)).mp x.property hit).elim

omit [Fintype P] in
/-- The local options in (2) are exactly restrictions of global monotone
maps agreeing with g on the skeleton. Thus using all such global maps only
duplicates columns, and every local distribution has a lift. -/
theorem local_iff (g : P → Cube r) (key : OnSkeleton A g) (i : I) (f : P → Cube r) :
    ((∀ x y : A, idx x = i → idx y = i → x ≤ y → f x ⊆ f y) ∧
      ∀ x : A, idx x = i → Fits A g x (f x)) ↔
    ∃ F : P → Cube r, Monotone F ∧ (∀ z, z ∉ A → F z = g z) ∧
      ∀ x : A, idx x = i → F x = f x := by
  constructor
  · rintro ⟨mo,fits⟩
    let S := {x : P | x ∉ A ∨ ∃ hx : x ∈ A, idx ⟨x,hx⟩ = i}
    let v := fun x => if x ∈ A then f x else g x
    have ord (x y : P) (hx : x ∈ S) (hy : y ∈ S) (xy : x ≤ y) : v x ⊆ v y := by
      rcases hx with hx|⟨hx,e⟩ <;> rcases hy with hy|⟨hy,u⟩ <;>
        simp only [v,hx,hy,if_pos,if_neg,not_false_eq_true]
      · exact key.2 hx hy xy
      · exact (fits ⟨y,hy⟩ u x hx).1 xy
      · exact (fits ⟨x,hx⟩ e y hy).2 xy
      · exact mo ⟨x,hx⟩ ⟨y,hy⟩ e u xy
    let F := fun x => univ.filter fun j => ∃ y ∈ S, y ≤ x ∧ j ∈ v y
    have agree (x) (hx : x ∈ S) : F x = v x := by
      ext j
      constructor
      · intro e
        obtain ⟨y,hy,yx,p⟩ := (mem_filter.mp e).2
        exact ord y x hy hx yx p
      · exact fun h => mem_filter.mpr ⟨mem_univ _,x,hx,le_rfl,h⟩
    refine ⟨F,?_,fun z hz => (agree z (.inl hz)).trans (if_neg hz),?_⟩
    · intro x y xy j h
      obtain ⟨a,ha,ax,p⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _,a,ha,ax.trans xy,p⟩
    · intro x h
      exact (agree _ (.inr ⟨x.property,h⟩)).trans (if_pos x.property)
  · rintro ⟨F,hf,fix,eq⟩
    constructor
    · intro x y hx hy xy
      rw [← eq x hx,← eq y hy]
      exact hf xy
    · intro x hx z hz
      rw [← eq x hx,← fix z hz]
      exact ⟨fun h => hf h,fun h => hf h⟩

#print axioms enlarge
#print axioms local_iff

end
end Blocks
