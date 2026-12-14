import TenMix
import TenOpt
import ProbBase

/-!
# Invariance under regrouping incomparable components
GPT、甄喜亮、胡涵

Sample independently from each row, keep exactly its own outside
vertices, and paste the samples on their common skeleton. No assumption
on the size or cleanliness of the blocks is needed.
-/
namespace Blocks
open Finset BooleanExtensions TestRounding
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]

theorem joint_marginal (p : I → Law X) (i : I) (f : X → ℝ) :
    (joint p).avg (fun t => f (t i)) = (p i).avg f := by
  let g := fun (j : I) (x : X) => (p j).w x * (if i=j then f x else 1)
  have left (j : I) : ∑ x, g j x = if i=j then (p i).avg f else 1 := by
    by_cases h : i=j
    · subst j; simp [g,Law.avg]
    · simp [g,h,Law.total]
  have right (t : I → X) : ∏ j, g j (t j) = (joint p).w t * f (t i) := by
    simp only [g,prod_mul_distrib,prod_ite_eq,mem_univ,ite_true,joint]
  have e := Fintype.prod_sum (κ:=fun _ => X) g
  simp only [left,right,prod_ite_eq,mem_univ,ite_true] at e
  exact e.symm

abbrev supportLaw (p : Law X) := {t : X // 0 < p.w t}

theorem support_avg (p : Law X) (f : X → ℝ) :
    ∑ t : supportLaw p, p.w t.val * f t.val = p.avg f := by
  have e := Fintype.sum_subtype_add_sum_subtype (fun x => 0 < p.w x) (fun x => p.w x * f x)
  have h : ∑ t : {x : X // ¬ 0 < p.w x}, p.w t.val * f t.val = 0 := by
    apply sum_eq_zero
    intro t _
    rw [le_antisymm (le_of_not_gt t.property) (p.nn _),zero_mul]
  rw [h,add_zero] at e
  exact e

variable {P : Type} [PartialOrder P] [Fintype P] {A : Set P} {idx : A → I}
variable {r : ℕ} {g : P → Cube r} {w : I → (P → Cube r) → ℝ} {L : ℝ}

/-- Any scheme for rows with no cross-row comparisons admits a single
    joint distribution on global maps with the same column expectations. -/
theorem Feasible.global_law (hf : Feasible idx g w L)
    (same : ∀ x y : A, x ≤ y → idx x = idx y) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (F : Ω → P → Cube r),
      (∀ t, 0 ≤ p t) ∧ (∑ t, p t = 1) ∧ (∀ t, Monotone (F t)) ∧
      (∀ t x, x ∉ A → F t x = g x) ∧
      (∀ v, ∑ t, p t * countAll (F t) v = occupied A g v + load (demand idx) w v) := by
  let Q : I → Law (P → Cube r) := fun i => ⟨w i,hf.prob.1 i,hf.prob.2 i⟩
  let p := joint Q
  let Ω := supportLaw p
  let F := fun (t : Ω) (x : P) => if hx : x ∈ A then t.val (idx ⟨x,hx⟩) x else g x
  have valid (t : Ω) (i : I) : Monotone (t.val i) ∧ ∀ z, z ∉ A → t.val i z = g z :=
    hf.valid i _ (joint_pos (p:=Q) t.property i)
  have outside (t : Ω) (x : A) : F t x = t.val (idx x) x := dif_pos x.property
  have fix (t : Ω) (x : P) (hx : x ∉ A) : F t x = g x := dif_neg hx
  have mono (t : Ω) : Monotone (F t) := by
    intro x y xy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · let a : A := ⟨x,hx⟩
      let b : A := ⟨y,hy⟩
      change F t a ≤ F t b
      rw [outside,outside,same a b xy]
      exact (valid _ _).1 xy
    · let a : A := ⟨x,hx⟩
      change F t a ≤ F t y
      rw [outside,fix _ _ hy,← (valid t (idx a)).2 y hy]
      exact (valid _ _).1 xy
    · let b : A := ⟨y,hy⟩
      change F t x ≤ F t b
      rw [outside,fix _ _ hx,← (valid t (idx b)).2 x hx]
      exact (valid _ _).1 xy
    · rw [fix _ _ hx,fix _ _ hy]
      exact hf.key.2 hx hy xy
  have total : ∑ t : Ω, p.w t.val = 1 := by
    simpa using support_avg p (fun _ => 1)
  refine ⟨Ω,_,fun t => p.w t.val,F,fun _ => p.nn _,total,mono,fix,?_⟩
  intro v
  have col (t : Ω) :
      countAll (F t) v = occupied A g v + ∑ i, demand idx i (t.val i) v := by
    have oc : occupied A (F t) v = occupied A g v := by
      unfold occupied
      rw [filter_congr (s:=skeleton A) (p:=fun x => F t x = v) (q:=fun x => g x = v)
        (fun x hx => by dsimp only; rw [fix t x ((mem_sk _ _).mp hx)])]
    have eq (i) : demand idx i (F t) v = demand idx i (t.val i) v := by
      unfold demand
      congr 2
      apply filter_congr
      intro x _
      rw [outside t x]
      exact and_congr_right fun h => by rw [h]
    simpa only [countAll,load,pureRows,ite_mul,one_mul,zero_mul,sum_ite_eq,
      mem_univ,ite_true,oc,eq] using (pure_load idx (F t) v).symm
  simp only [col,mul_add,sum_add_distrib,←sum_mul,total,one_mul,mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact (support_avg p (fun t => demand idx i (t i) v)).trans
    (joint_marginal Q i (fun f => demand idx i f v))

theorem Feasible.regroup (hf : Feasible idx g w L)
    (same : ∀ x y : A, x ≤ y → idx x = idx y) (jdx : A → J) :
    ∃ w', Feasible jdx g w' L := by
  obtain ⟨Ω,fin,p,F,pos,one,mono,fix,column⟩ := hf.global_law same
  exact mix jdx g hf.key p pos one F mono fix (fun v => (column v).le.trans (hf.bound v))

variable {jdx : A → J}

theorem costs_invariant (hi : ∀ x y : A, x ≤ y → idx x = idx y)
    (hj : ∀ x y : A, x ≤ y → jdx x = jdx y) : costs idx = costs jdx := by
  ext c
  constructor
  · rintro ⟨r,len,g,w,L,hf,eq⟩
    obtain ⟨w',hw'⟩ := hf.regroup hi jdx
    exact ⟨r,len,g,w',L,hw',eq⟩
  · rintro ⟨r,len,g,w,L,hf,eq⟩
    obtain ⟨w',hw'⟩ := hf.regroup hj idx
    exact ⟨r,len,g,w',L,hw',eq⟩

theorem Lambda_invariant (hi : ∀ x y : A, x ≤ y → idx x = idx y)
    (hj : ∀ x y : A, x ≤ y → jdx x = jdx y) : Lambda idx = Lambda jdx :=
  congrArg sInf (costs_invariant hi hj)

theorem opt_invariant (hi : ∀ x y : A, x ≤ y → idx x = idx y)
    (hj : ∀ x y : A, x ≤ y → jdx x = jdx y) (ho : OptAt idx r) : OptAt jdx r := by
  obtain ⟨len,g,w,L,hf,eq⟩ := ho
  obtain ⟨w',hw'⟩ := hf.regroup hi jdx
  exact ⟨len,g,w',L,hw',(Lambda_invariant hj hi).trans eq⟩

theorem rStar_invariant (hi : ∀ x y : A, x ≤ y → idx x = idx y)
    (hj : ∀ x y : A, x ≤ y → jdx x = jdx y) : rStar idx = rStar jdx :=
  le_antisymm (rStar_le _ (opt_invariant hj hi (opt_star _)))
    (rStar_le _ (opt_invariant hi hj (opt_star _)))

#print axioms Lambda_invariant
#print axioms rStar_invariant
end
end Blocks
