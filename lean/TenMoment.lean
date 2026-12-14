import ProbBase
import BlocksLP

/-! Second moments for independent Bernoulli coordinates of a finite
colouring.  All expectations are unconditional. -/
open TestRounding Finset
open scoped Classical
noncomputable section
namespace Moment
set_option maxHeartbeats 1150000
variable {Ω V X : Type} [Fintype Ω] [Fintype V] [Fintype X]

omit [Fintype V] in
theorem sum_avg (P : Law Ω) (T : Finset V) (f : V → Ω → ℝ) :
    P.avg (fun z => ∑ x ∈ T, f x z) = ∑ x ∈ T, P.avg (f x) := by
  simp only [Law.avg,mul_sum];rw [sum_comm]

theorem avg_sub (P : Law Ω) (f g : Ω → ℝ) :
    P.avg (fun x => f x - g x) = P.avg f - P.avg g := by
  simp only [Law.avg,mul_sub,sum_sub_distrib]

theorem abs_bound (P : Law Ω) (f : Ω → ℝ) (t : ℝ) (pos : 0 < t)
    {B : ℝ} (sq : P.avg (fun z => (f z)^2) ≤ B) :
    P.avg (fun z => |f z|) ≤ t + B/t := by
  have z : P.avg (fun z => t * |f z|) ≤ P.avg (fun z => t^2 + (f z)^2) :=
    P.avg_le fun z => by nlinarith [sq_nonneg (t-|f z|),sq_abs (f z),sq_nonneg t,sq_nonneg (f z)]
  rw [Law.avg_scale,Law.avg_add,Law.avg_const] at z
  rw [← sub_le_iff_le_add',le_div_iff₀ pos]
  linarith

def label (i : X) (z : V → X) (x : V) : ℝ := if z x = i then 1 else 0

theorem indicator (P : V → Law X) (x : V) (i : X) :
    (joint P).avg (fun z => label i z x) = (P x).w i := by
  let g (j : V) (a : X) := (P j).w a * (if j = x then if a=i then 1 else 0 else 1)
  have e (z : V → X) : ∏ j, g j (z j) = (joint P).w z * label i z x := by
    unfold g
    rw [prod_mul_distrib,prod_eq_single_of_mem x (mem_univ _) (f:=fun j =>
      if j=x then if z j=i then (1:ℝ) else 0 else 1) (fun _ _ ne => if_neg ne)]
    simp only [if_true,joint,label]
  have m (j : V) : ∑ a, g j a = if j=x then (P x).w i else 1 := by
    by_cases h : j=x
    · subst j
      simp [g,mul_ite]
    · simp [g,h,(P j).total]
  unfold Law.avg
  simp only [← e]
  rw [← Fintype.prod_sum]
  simp [m]

def Depends (S : Finset V) (f : (V → X) → ℝ) :=
  ∀ z w, (∀ i ∈ S, z i = w i) → f z = f w

theorem indep (P : V → Law X) {S T : Finset V} (dis : Disjoint S T)
    {f g : (V → X) → ℝ} (hf : Depends S f) (hg : Depends T g) :
    (joint P).avg (fun z => f z * g z) = (joint P).avg f * (joint P).avg g := by
  let swap : (V → X) × (V → X) → (V → X) × (V → X) := fun z =>
    (fun j => if j ∈ S then z.1 j else z.2 j, fun j => if j ∈ S then z.2 j else z.1 j)
  have inv : Function.Involutive swap := by
    intro z
    apply Prod.ext <;> funext j <;> by_cases h : j ∈ S <;> simp [swap,h]
  let q := joint P
  let F := fun z : (V → X) × (V → X) => q.w z.1 * (f z.1 * g z.1) * q.w z.2
  let G := fun z : (V → X) × (V → X) => (q.w z.1*f z.1)*(q.w z.2*g z.2)
  have point (z) : F (swap z) = G z := by
    have w : q.w (swap z).1 * q.w (swap z).2 = q.w z.1 * q.w z.2 := by
      simp only [q,joint,← prod_mul_distrib]
      apply prod_congr rfl
      intro j _
      by_cases h : j ∈ S <;> simp [swap,h,mul_comm]
    have a := hf (swap z).1 z.1 fun j h => by simp [swap,h]
    have b := hg (swap z).1 z.2 fun j h => by
      simp [swap,show j ∉ S from fun y => disjoint_left.mp dis y h]
    unfold F G
    rw [a,b]
    linear_combination (f z.1*g z.2) * w
  have eq : ∑ z, F z = ∑ z, G z := by
    rw [← Equiv.sum_comp (inv.toPerm swap) F]
    exact sum_congr rfl fun z _ => point z
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  change q.avg _ = q.avg f * q.avg g
  rw [← mul_one (q.avg (fun z => f z * g z)),← q.total]
  unfold Law.avg
  rw [sum_mul_sum,sum_mul_sum]
  exact eq

def diff (i : X) (T : Finset V) (w : ℝ) (z : V → X) :=
  w * ∑ x ∈ T, label i z x - 1

omit [Fintype V] [Fintype X] in
theorem only_diff (i : X) (T : Finset V) (w) : Depends T (diff i T w) := by
  intro f g e
  unfold diff
  congr 2
  exact sum_congr rfl fun x hx => by simp [label,e x hx]

theorem cov_one {i : X} (P : V → Law X) {x y : V} {p : ℝ}
    (px : (P x).w i = p) (py : (P y).w i = p) :
    (joint P).avg (fun z => (label i z x-p)*(label i z y-p)) ≤ if x=y then p else 0 := by
  have a := (indicator P x i).trans px
  by_cases e : x=y
  · subst y
    rw [if_pos rfl]
    have t (z : V → X) : (label i z x-p)*(label i z x-p) =
        (1-2*p)*label i z x+p^2 := by unfold label;split <;> ring
    simp only [t,Law.avg_add,Law.avg_const,Law.avg_scale,a]
    nlinarith
  rw [if_neg e,indep P (show Disjoint ({x}:Finset V) {y} by simpa using Ne.symm e)
    (f:=fun z => label i z x - p) (g:=fun z => label i z y - p)
    (by intro z u h; simp [label,h x (mem_singleton_self _)])
    (by intro z u h; simp [label,h y (mem_singleton_self _)])]
  rw [avg_sub,Law.avg_const,a,sub_self,zero_mul]

theorem cov (P : V → Law X) (i : X) {S T : Finset V} {p w : ℝ}
    (s : ∀ x ∈ S, (P x).w i = p) (t : ∀ x ∈ T, (P x).w i = p)
    (ps : w*S.card*p=1) (pt : w*T.card*p=1) :
    (joint P).avg (fun z => diff i S w z * diff i T w z) ≤
      w^2 * ((S ∩ T).card * p) := by
  have center {U : Finset V} (h : w*U.card*p=1) (z : V → X) :
      diff i U w z = w*∑ x ∈ U, (label i z x-p) := by
    rw [diff,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sub,← mul_assoc,h]
  have product (z : V → X) : diff i S w z * diff i T w z =
      w^2 * ∑ x ∈ S, ∑ y ∈ T, (label i z x-p)*(label i z y-p) := by
    rw [center ps,center pt,← sum_mul_sum]
    ring
  simp only [product,Law.avg_scale,sum_avg]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have e : ∑ x ∈ S, ∑ y ∈ T, (if x=y then p else 0) = ((S ∩ T).card:ℝ) * p := by
    simp [sum_ite_eq,← sum_filter,filter_mem_eq_inter]
  rw [← e]
  exact sum_le_sum fun x hx => sum_le_sum fun y hy => cov_one P (s _ hx) (t _ hy)

theorem var (P : V → Law X) (i : X) {S : Finset V} {p w : ℝ}
    (s : ∀ x ∈ S, (P x).w i = p) (ps : w*S.card*p=1) :
    (joint P).avg (fun z => (diff i S w z)^2) ≤ w := by
  have l := cov P i s s ps ps
  rw [inter_self,show w^2*((S.card:ℝ)*p)=w by linear_combination w*ps] at l
  simpa [pow_two] using l

end Moment
