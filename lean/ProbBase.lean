import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Finite product laws for the four independent sampling steps in §2. -/
namespace TestRounding
open Finset
open scoped Classical
noncomputable section

variable {I X J : Type*} [Fintype I] [Fintype X]

structure Law (X : Type*) [Fintype X] where
  w : X → ℝ
  nn : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

def Law.avg (p : Law X) (f : X → ℝ) := ∑ x, p.w x * f x

def Law.prob (p : Law X) (A : X → Prop) := p.avg fun x => if A x then 1 else 0

theorem Law.avg_le (p : Law X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    p.avg f ≤ p.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nn x)

@[simp] theorem Law.avg_const (p : Law X) (c : ℝ) : p.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, p.total, one_mul]

theorem Law.avg_add (p : Law X) (f g : X → ℝ) :
    p.avg (fun x => f x + g x) = p.avg f + p.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem Law.avg_scale (p : Law X) (c : ℝ) (f : X → ℝ) :
    p.avg (fun x => c * f x) = c * p.avg f := by
  simp only [avg, mul_sum, mul_left_comm c]

theorem Law.avg_sum (p : Law X) [Fintype J] (f : J → X → ℝ) :
    p.avg (fun x => ∑ j, f j x) = ∑ j, p.avg (f j) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem Law.prob_nn (p : Law X) (A : X → Prop) : 0 ≤ p.prob A := by
  simpa only [avg_const, prob] using (p.avg_le (f := fun _ => 0)
    (g := fun x => if A x then (1:ℝ) else 0) fun x => by dsimp only; split <;> simp)

theorem Law.prob_le (p : Law X) {A B : X → Prop} (h : ∀ x, A x → B x) :
    p.prob A ≤ p.prob B := by
  apply p.avg_le
  intro x
  by_cases a : A x
  · simp [a,h x a]
  · simp only [a, ↓reduceIte]
    split <;> simp

theorem Law.prob_union (p : Law X) (A B : X → Prop) :
    p.prob (fun x => A x ∨ B x) ≤ p.prob A + p.prob B := by
  unfold prob
  rw [← avg_add]
  apply p.avg_le
  intro x
  by_cases a : A x <;> by_cases b : B x <;> norm_num [a,b]

theorem Law.prob_diff (p : Law X) (A B : X → Prop) :
    p.prob (fun x => ¬ A x ∧ B x) + p.prob (fun x => A x ∧ B x) = p.prob B := by
  unfold prob
  rw [← avg_add]
  congr 1
  funext x
  by_cases a : A x <;> simp [a]

theorem Law.exists_of_pos (p : Law X) {A : X → Prop} (h : 0 < p.prob A) :
    ∃ x, 0 < p.w x ∧ A x := by
  by_contra h'
  apply h.ne'
  apply sum_eq_zero
  intro x _
  by_cases a : A x
  · have z : p.w x = 0 := le_antisymm (not_lt.mp fun hx => h' ⟨x,hx,a⟩) (p.nn x)
    simp [z]
  · simp [a]

def joint (p : I → Law X) : Law (I → X) where
  w x := ∏ i, (p i).w (x i)
  nn _ := prod_nonneg fun i _ => (p i).nn _
  total := by rw [← Fintype.prod_sum]; simp [Law.total]

theorem joint_pos {p : I → Law X} {x : I → X} (h : 0 < (joint p).w x) (i : I) :
    0 < (p i).w (x i) := by
  apply lt_of_le_of_ne ((p i).nn _)
  intro he
  exact h.ne' (prod_eq_zero (mem_univ i) he.symm)

/-- Dependence on a specified set of coordinates. -/
def Local (s : Finset I) (A : (I → X) → Prop) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → (A x ↔ A y)

/-- Swapping coordinates in a pair of samples preserves the joint weight.
This proves independence against *any* event on the complementary coordinates. -/
theorem independent (p : I → Law X) {s : Finset I} {A B : (I → X) → Prop}
    (ha : Local s A) (hb : Local sᶜ B) :
    (joint p).prob (fun x => A x ∧ B x) = (joint p).prob A * (joint p).prob B := by
  let swap : (I → X) × (I → X) → (I → X) × (I → X) := fun z =>
    (fun i => if i ∈ s then z.1 i else z.2 i, fun i => if i ∈ s then z.2 i else z.1 i)
  have inv : Function.Involutive swap := by
    intro z
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ s <;> simp [swap,h]
  let q := joint p
  let f := fun z : (I → X) × (I → X) =>
    (q.w z.1 * if A z.1 ∧ B z.1 then (1:ℝ) else 0) * q.w z.2
  let g := fun z : (I → X) × (I → X) =>
    (q.w z.1 * if A z.1 then (1:ℝ) else 0) * (q.w z.2 * if B z.2 then 1 else 0)
  have point : ∀ z, f (swap z) = g z := by
    intro z
    have w : q.w (swap z).1 * q.w (swap z).2 = q.w z.1 * q.w z.2 := by
      change (∏ i, (p i).w ((swap z).1 i)) * (∏ i, (p i).w ((swap z).2 i)) =
        (∏ i, (p i).w (z.1 i)) * (∏ i, (p i).w (z.2 i))
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      by_cases h : i ∈ s <;> simp [swap,h,mul_comm]
    have a := ha (swap z).1 z.1 fun i h => by simp [swap,h]
    have b := hb (swap z).1 z.2 fun i h => by simp [swap, mem_compl.mp h]
    by_cases h : A z.1 <;> by_cases k : B z.2 <;> simp [f,g,a,b,h,k,w]
  have eq : ∑ z, f z = ∑ z, g z := by
    rw [← Equiv.sum_comp (inv.toPerm swap) f]
    exact sum_congr rfl fun z _ => point z
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  change q.prob (fun x => A x ∧ B x) = q.prob A * q.prob B
  rw [← mul_one (q.prob (fun x => A x ∧ B x)), ← q.total]
  unfold Law.prob Law.avg
  rw [sum_mul_sum,sum_mul_sum]
  refine Eq.trans ?_ eq
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : A i ∧ B i <;> simp only [f,h,↓reduceIte]

end
end TestRounding
