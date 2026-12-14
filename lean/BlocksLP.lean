import BlocksSparse

/-!
# Prefix linear program on a finite poset

GPT、甄喜亮、胡涵

A is the set of vertices outside the skeleton. The fibres of idx partition A.
An option is indexed by a global monotone prefix map. Only its restriction to
the row's component affects the constraint. This repeats some local columns.
-/
namespace Blocks
open BooleanExtensions Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I]
variable {A : Set P} (idx : A → I) {r : ℕ}

structure Decomposition (h : ℕ) : Prop where
  small : ∀ i, (univ.filter fun x : A => idx x = i).card ≤ h
  component : ∀ x y : A, x ≤ y → idx x = idx y
  clean : ∀ x y : A, ∀ z : P, x.val ≤ z → z ≤ y.val → z ∈ A

def demand (i : I) (f : P → Cube r) (v : Cube r) : ℝ :=
  ((univ.filter fun x : A => idx x = i ∧ f x.val = v).card : ℝ)

def occupied (A : Set P) (g : P → Cube r) (v : Cube r) : ℝ :=
  (((skeleton A).filter fun x => g x = v).card : ℝ)

structure Feasible (g : P → Cube r) (w : I → (P → Cube r) → ℝ) (L : ℝ) : Prop where
  key : OnSkeleton A g
  prob : Stochastic w
  valid : ∀ i f, 0 < w i f → Monotone f ∧ ∀ z, z ∉ A → f z = g z
  bound : ∀ v, occupied A g v + load (demand idx) w v ≤ L

def costs : Set ℝ := {c | ∃ (r : ℕ), r ≤ (skeleton A).card - 1 ∧
  ∃ (g : P → Cube r) (w : I → (P → Cube r) → ℝ) (L : ℝ),
  Feasible idx g w L ∧ c = 2 ^ r * L}

def Lambda : ℝ := sInf (costs idx)


omit [PartialOrder P] in
theorem total_demand (w : I → (P → Cube r) → ℝ) (hw : Stochastic w) :
    ∑ v, load (demand idx) w v = Fintype.card A := by
  have one (i : I) (f : P → Cube r) :
      (∑ v, demand idx i f v) = ((univ.filter fun x : A => idx x = i).card : ℝ) := by
    unfold demand
    rw [← Nat.cast_sum]
    simp only [← filter_filter]
    rw [sum_card_fiberwise_eq_card_filter _ _ (fun x : A => f x.val)]
    simp
  unfold load
  rw [sum_comm]
  have e (i : I) : (∑ v, ∑ f, w i f * demand idx i f v) =
      ((univ.filter fun x : A => idx x = i).card : ℝ) := by
    rw [sum_comm]
    simp only [← mul_sum,one,← sum_mul,hw.2,one_mul]
  simp only [e]
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter univ univ idx]
  simp

theorem lower {c : ℝ} (hc : c ∈ costs idx) : (Fintype.card P : ℝ) ≤ c := by
  obtain ⟨r,_,g,w,L,hf,rfl⟩ := hc
  have s := sum_le_sum (s := univ) (fun v _ => hf.bound v)
  rw [sum_add_distrib,total_demand idx w hf.prob,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at s
  have a : ∑ v, occupied A g v = ((skeleton A).card:ℝ) := by
    unfold occupied
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    simp
  have t : Fintype.card A + (skeleton A).card = Fintype.card P := by
    change Fintype.card {x : P // x ∈ A} + _ = _
    rw [Fintype.card_subtype]
    exact (filter_card_add_filter_neg_card_eq_card (s := univ) (· ∈ A)).trans card_univ
  rw [a,add_comm,← Nat.cast_add,t] at s
  exact s

theorem Lambda_le {c : ℝ} (hc : c ∈ costs idx) : Lambda idx ≤ c :=
  csInf_le ⟨Fintype.card P,fun _ h => lower idx h⟩ hc

def pureRows (I : Type) (g : P → Cube r) : I → (P → Cube r) → ℝ :=
  fun _ f => if g = f then 1 else 0

omit [PartialOrder P] in
theorem pure_load (g : P → Cube r) (v : Cube r) :
    occupied A g v + load (demand idx) (pureRows I g) v =
      ((univ.filter fun x => g x = v).card : ℝ) := by
  have l : load (demand idx) (pureRows I g) v =
      ((univ.filter fun x : A => g x.val = v).card : ℝ) := by
    simp only [load,pureRows,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,demand]
    have e : ∀ i, (univ.filter fun x : A => idx x = i ∧ g x.val = v) =
        ((univ.filter fun x : A => g x.val = v).filter fun x => idx x = i) := by
      intro i
      rw [filter_filter]
      exact filter_congr fun _ _ => and_comm
    simp only [e]
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter _ univ idx]
    simp
  rw [l,occupied,← Nat.cast_add]
  congr 1
  have e : ((univ.filter fun x : A => g x.val = v).card) =
      ((univ.filter fun x : P => g x = v).filter fun x => x ∈ A).card := by
    apply card_bij (fun x _ => x.val)
    · intro x h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,x.property⟩
    · exact fun _ _ _ _ => Subtype.ext
    · intro x h
      obtain ⟨h,hx⟩ := mem_filter.mp h
      exact ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩
  rw [e,add_comm]
  convert filter_card_add_filter_neg_card_eq_card (s := univ.filter fun x => g x = v) (· ∈ A)
    using 2
  rw [skeleton,filter_filter,filter_filter]
  exact congrArg Finset.card (filter_congr fun _ _ => and_comm)

theorem pure_feasible (g : P → Cube r) (hg : OnSkeleton A g) (mono : Monotone g)
    (L : ℝ) (hL : ∀ v, ((univ.filter fun x : P => g x = v).card : ℝ) ≤ L) :
    Feasible idx g (pureRows I g) L := by
  refine ⟨hg,⟨?_,?_⟩,?_,?_⟩
  · intro i j
    unfold pureRows
    split <;> simp
  · intro i
    simp [pureRows]
  · intro i f e
    have h : g = f := by
      by_contra h
      simp [pureRows,h] at e
    subst f
    exact ⟨mono,fun _ _ => rfl⟩
  · intro v
    rw [pure_load]
    exact hL v

theorem project {n : ℕ} (hn : Admits P n) : (2:ℝ)^n ∈ costs idx := by
  obtain ⟨f,hf⟩ := hn
  obtain ⟨K,hk,sep⟩ := small_key f (skeleton A) (fun _ _ _ _ h => hf.1 h)
  let e := KeyEquiv K
  let g := fun x => (BooleanExtensions.split e (f x)).1
  have mono : Monotone g := fun _ _ h => ((split_le _ _ _).mp (hf.2 h)).1
  have size : K.card ≤ n := by simpa using card_le_univ K
  refine ⟨K.card,hk,g,_,2^(n-K.card),
    pure_feasible idx g (key_skeleton A f hf K sep) mono _ ?_,?_⟩
  · intro v
    let X := univ.filter fun x => g x = v
    let d := fun x => (BooleanExtensions.split e (f x)).2
    have inj : Set.InjOn d X := by
      intro x hx y hy h
      apply hf.1
      apply (BooleanExtensions.split e).injective
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h
    have t := card_le_univ (X.image d)
    rw [card_image_of_injOn inj,Fintype.card_finset,Fintype.card_fin] at t
    exact_mod_cast t
  · rw [← pow_add,Nat.add_sub_of_le size]

/-- Closedness for a fixed skeleton uses compactness only in the probability
coordinates. The last coordinate is the scaled upper bound, which is unbounded. -/
private theorem fixed_closed (g : P → Cube r) :
    IsClosed {c : ℝ | ∃ (w : I → (P → Cube r) → ℝ) (L : ℝ),
      Feasible idx g w L ∧ c = 2 ^ r * L} := by
  let W := Set.Icc (0 : I → (P → Cube r) → ℝ) 1
  let p : ℝ := 2^r
  have hp : p ≠ 0 := by unfold p; positivity
  let K := {z : W × ℝ | Feasible idx g z.1.val (z.2 / p)}
  have e : {c : ℝ | ∃ (w : I → (P → Cube r) → ℝ) (L : ℝ),
      Feasible idx g w L ∧ c = 2 ^ r * L} = Prod.snd '' K := by
    ext c
    constructor
    · rintro ⟨w,L,h,rfl⟩
      have inW : w ∈ W := by
        refine ⟨h.prob.1,?_⟩
        intro i f
        change w i f ≤ 1
        rw [← h.prob.2 i]
        exact single_le_sum (s := univ) (fun j _ => h.prob.1 i j) (mem_univ _)
      refine ⟨(⟨w,inW⟩,p*L),?_,rfl⟩
      change Feasible idx g w (p * L / p)
      rw [mul_comm, mul_div_cancel_right₀ _ hp]
      exact h
    · rintro ⟨⟨w,a⟩,ha,rfl⟩
      exact ⟨w.val,a/p,ha,(mul_div_cancel₀ a hp).symm⟩
  rw [e]
  apply isClosedMap_snd_of_compactSpace
  have co (i f) : Continuous (fun z : W × ℝ => z.1.val i f) :=
    (continuous_apply f).comp ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_fst))
  have same : K = {z : W × ℝ | OnSkeleton A g ∧ (∀ i, ∑ f, z.1.val i f = 1) ∧
      (∀ i f, 0 < z.1.val i f → Monotone f ∧ ∀ a, a ∉ A → f a = g a) ∧
      (∀ v, occupied A g v + load (demand idx) z.1.val v ≤ z.2 / p)} := by
    ext z
    exact ⟨fun h => ⟨h.key,h.prob.2,h.valid,h.bound⟩,
      fun h => ⟨h.1,⟨z.1.property.1,h.2.1⟩,h.2.2.1,h.2.2.2⟩⟩
  rw [same,Set.setOf_and,Set.setOf_and,Set.setOf_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · by_cases h : OnSkeleton A g <;> simp [h]
  · rw [Set.setOf_forall]
    exact isClosed_iInter fun i =>
      isClosed_eq (continuous_finset_sum _ fun f _ => co i f) continuous_const
  · rw [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro f
    by_cases h : Monotone f ∧ ∀ a, a ∉ A → f a = g a
    · convert (isClosed_univ : IsClosed (Set.univ : Set (W × ℝ))) using 1
      exact Set.eq_univ_of_forall (fun _ _ => h)
    · simp only [h,imp_false,not_lt]
      exact isClosed_le (co i f) continuous_const
  · rw [Set.setOf_forall]
    apply isClosed_iInter
    intro v
    apply isClosed_le _ (continuous_snd.div_const p)
    exact continuous_const.add (continuous_finset_sum _ fun i _ =>
      continuous_finset_sum _ fun f _ => (co i f).mul continuous_const)

theorem attained : Lambda idx ∈ costs idx := by
  have closed : IsClosed (costs idx) := by
    have eq : costs idx = ⋃ r : Fin ((skeleton A).card - 1 + 1), ⋃ g : P → Cube r.val,
        {c : ℝ | ∃ (w : I → (P → Cube r.val) → ℝ) (L : ℝ),
          Feasible idx g w L ∧ c = 2 ^ r.val * L} := by
      ext c
      simp only [costs,Set.mem_setOf_eq,Set.mem_iUnion]
      constructor
      · rintro ⟨r,h,g,a⟩
        exact ⟨⟨r,Nat.lt_succ_of_le h⟩,g,a⟩
      · rintro ⟨r,g,a⟩
        exact ⟨r.val,Nat.le_of_lt_succ r.isLt,g,a⟩
    rw [eq]
    exact isClosed_iUnion_of_finite fun _ =>
      isClosed_iUnion_of_finite fun g => fixed_closed idx g
  exact closed.csInf_mem ⟨_,project idx (dim_spec (P := P))⟩
    ⟨Fintype.card P,fun _ h => lower idx h⟩

theorem sandwich : (Fintype.card P : ℝ) ≤ Lambda idx ∧ Lambda idx ≤ (2:ℝ)^(dim P) :=
  ⟨lower idx (attained idx),Lambda_le idx (project idx dim_spec)⟩

#print axioms attained
#print axioms sandwich

end
end Blocks
