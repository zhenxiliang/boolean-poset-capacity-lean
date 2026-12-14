import LongPlan

/-!
# Exact expected load for the two-bit mixture
GPT、甄喜亮、胡涵
-/
namespace LongChains
open Finset Blocks BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000
variable {a k M D : ℕ} {base : Bool}

theorem row_demand (i : Fin M) (c : Bool × Bool) (v : Cube (a+2)) :
    demand (index a k M D base) (.inl i) (plan c) v ≤
      if (tailKey v).1 = c.1 then (k:ℝ) else 0 := by
  letI : DecidableEq (Fin M ⊕ Fin D) := fun a b => Classical.propDecidable (a = b)
  let T := univ.filter fun x : outside a k M D base => idx x = .inl i ∧ plan c x.val = v
  change (T.card : ℝ) ≤ _
  have shape (x : outside a k M D base) (hx : x ∈ T) :
      ∃ j : Fin (2*k), x = ⟨.row (i,j),trivial⟩ ∧ tailKey v = (c.1,decide (k ≤ j.val)) := by
    obtain ⟨e,q⟩ := (mem_filter.mp hx).2
    rcases external x with ⟨u,j,rfl⟩|⟨d,rfl⟩
    · change Sum.inl u = Sum.inl (β:=Fin D) i at e
      cases e
      exact ⟨j,rfl,by rw [← q]; exact tailKey_row _ _⟩
    · cases e
  by_cases h : (tailKey v).1 = c.1
  · rw [if_pos h]
    let pos := fun j : Fin k => if (tailKey v).2 then k+j.val else j.val
    have size (j : Fin k) : pos j < 2*k := by unfold pos; split <;> omega
    let f := fun j : Fin k =>
      (⟨.row (i,⟨pos j,size j⟩),trivial⟩ : outside a k M D base)
    have inc : T ⊆ univ.image f := by
      intro x hx
      obtain ⟨j,rfl,eq⟩ := shape x hx
      have point (z : Fin k) (hz : pos z = j.val) :
          (⟨.row (i,j),trivial⟩ : outside a k M D base) ∈ univ.image f :=
        mem_image.mpr ⟨z,mem_univ _,by simp [f]; exact Fin.ext hz⟩
      by_cases lower : k ≤ j.val
      · exact point ⟨j.val-k,by omega⟩ (by simp [pos,eq,lower])
      · exact point ⟨j.val,by omega⟩ (by simp [pos,eq,lower])
    have b := (card_le_card inc).trans card_image_le
    rw [card_univ,Fintype.card_fin] at b
    exact_mod_cast b
  · have empty : T = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨x,hx⟩
      obtain ⟨j,_,e⟩ := shape x hx
      exact h (by rw [e])
    simp [h,empty]

theorem dot_demand (d : Fin D) (c : Bool × Bool) (v : Cube (a+2)) :
    demand (index a k M D base) (.inr d) (plan c) v ≤
      if tailKey v = c then (1:ℝ) else 0 := by
  letI : DecidableEq (Fin M ⊕ Fin D) := fun a b => Classical.propDecidable (a = b)
  let T := univ.filter fun x : outside a k M D base => idx x = .inr d ∧ plan c x.val = v
  change (T.card : ℝ) ≤ _
  have shape (x : outside a k M D base) (hx : x ∈ T) :
      x = ⟨.dot d,trivial⟩ ∧ tailKey v = c := by
    obtain ⟨e,q⟩ := (mem_filter.mp hx).2
    rcases external x with ⟨u,j,rfl⟩|⟨z,rfl⟩
    · cases e
    · change Sum.inr z = Sum.inr (α:=Fin M) d at e
      cases e
      exact ⟨rfl,by rw [← q]; exact tailKey_dot _ _⟩
  by_cases h : tailKey v = c
  · rw [if_pos h]
    norm_cast
    exact card_le_one.mpr (fun x hx y hy => (shape x hx).1.trans (shape y hy).1.symm)
  · have empty : T = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨x,hx⟩
      exact h (shape x hx).2
    simp [h,empty]

def mix (a k M D : ℕ) (base : Bool) (i : Fin M ⊕ Fin D)
    (f : V a k M D base → Cube (a+2)) : ℝ :=
  (∑ c : Bool × Bool, pureRows (Fin M ⊕ Fin D) (plan c) i f) / 4

local instance (priority := high) classicalVertices : DecidableEq (V a k M D base) :=
  fun x y => Classical.propDecidable (x = y)

theorem mixed_row (i : Fin M ⊕ Fin D) (v : Cube (a+2)) :
    ∑ f, mix a k M D base i f * demand idx i f v =
    (∑ c : Bool × Bool, demand (index a k M D base) i (plan c) v) / 4 := by
  simp only [mix,div_mul_eq_mul_div,sum_mul,←sum_div]
  rw [sum_comm]
  simp only [pureRows,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,index]

theorem load_bound (v : Cube (a+2)) :
    load (demand (index a k M D base)) (mix a k M D base) v ≤
    (M:ℝ)*k/2 + D/4 := by
  unfold load
  rw [Fintype.sum_sum_type]
  have chain (i : Fin M) :
      ∑ f, mix a k M D base (.inl i) f * demand idx (.inl i) f v ≤ (k:ℝ)/2 := by
    rw [mixed_row]
    have s := sum_le_sum (s:=univ) (fun c _ => row_demand (base:=base) (D:=D) (k:=k) i c v)
    apply le_trans (div_le_div_of_nonneg_right s (by norm_num : (0:ℝ) ≤ 4))
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_bool]
    cases (tailKey v).1 <;> simp <;> linarith
  have point (d : Fin D) :
      ∑ f, mix a k M D base (.inr d) f * demand idx (.inr d) f v ≤ (1:ℝ)/4 := by
    rw [mixed_row]
    have s := sum_le_sum (s:=univ) (fun c _ => dot_demand (base:=base) (M:=M) (k:=k) d c v)
    apply le_trans (div_le_div_of_nonneg_right s (by norm_num : (0:ℝ) ≤ 4))
    simp
  apply add_le_add
  · simpa [index,mul_div_assoc] using sum_le_sum (s:=univ) (fun i _ => chain i)
  · simpa [index,mul_div_assoc] using sum_le_sum (s:=univ) (fun d _ => point d)

def level (k M D : ℕ) : ℝ := 1 + ((M:ℝ)*k/2 + D/4)

theorem mix_feasible (a k M D : ℕ) (base : Bool) :
    Feasible (index a k M D base) (plan (false,false)) (mix a k M D base) (level k M D) := by
  refine ⟨plan_key a k M D base,⟨?_,?_⟩,?_,?_⟩
  · intro i f
    apply div_nonneg _ (by norm_num)
    exact sum_nonneg fun c _ => by unfold pureRows; split <;> norm_num
  · intro i
    unfold mix
    rw [← sum_div,sum_comm]
    simp [pureRows]
  · intro i f hf
    have hit : ∃ c : Bool × Bool, plan c = f := by
      apply Classical.byContradiction
      intro h
      have no (c) : plan c ≠ f := fun e => h ⟨c,e⟩
      simp [mix,pureRows,no] at hf
    obtain ⟨c,rfl⟩ := hit
    exact ⟨plan_mono _,plan_fixed _⟩
  · intro v
    unfold level
    refine add_le_add ?_ (load_bound (base:=base) (M:=M) (k:=k) (D:=D) v)
    unfold occupied
    norm_cast
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    obtain ⟨hy,d⟩ := mem_filter.mp hy
    exact (plan_key a k M D base).1 ((mem_sk _ _).mp hx) ((mem_sk _ _).mp hy) (e.trans d.symm)

#print axioms mix_feasible
end
end LongChains
