import TenMoment

/-! Unconditional second moment for corrected fractional degrees.
The off-diagonal contribution is small when consecutive ranks have
codegree at most one. No independence of overlapping rows is assumed. -/
open Finset TestRounding
open scoped Classical
noncomputable section
namespace Moment
set_option maxHeartbeats 1400000
variable {V X : Type} [Fintype V] [Fintype X] {P : V → Law X} {i : X}
    {U : Finset V} {S : V → Finset V} {w p q : ℝ}

def noise (i : X) (S : V → Finset V) (w : ℝ) (j : V) (z : V → X) : ℝ :=
  label i z j * diff i (S j) w z

theorem paired {j k : V} (dis : Disjoint ({j,k}:Finset V) (S j ∪ S k))
    (s : ∀ x ∈ S j, (P x).w i = p) (t : ∀ x ∈ S k, (P x).w i = p)
    (ps : w*(S j).card*p = 1) (pt : w*(S k).card*p = 1) (pp : 0 ≤ p) (pl : p ≤ 1)
    (common : (S j ∩ S k).card ≤ 1) :
    (joint P).avg (fun z => noise i S w j z * noise i S w k z) ≤ w^2 := by
  let f (z : V → X) := label i z j * label i z k
  let g (z : V → X) := diff i (S j) w z * diff i (S k) w z
  have fl : Depends {j,k} f := by
    intro z u e
    simp only [f,label,e j (by simp),e k (by simp)]
  have gl : Depends (S j ∪ S k) g := by
    intro z u e
    unfold g
    rw [only_diff i (S j) w z u (fun x h => e x (mem_union_left _ h)),
      only_diff i (S k) w z u (fun x h => e x (mem_union_right _ h))]
  have z (v) : noise i S w j v * noise i S w k v = f v * g v := by
    unfold noise f g; ring
  simp only [z]
  rw [indep P dis fl gl]
  have a : 0 ≤ (joint P).avg f := by
    apply sum_nonneg
    intro x _
    apply mul_nonneg ((joint P).nn _)
    unfold f label
    split_ifs <;> norm_num
  have b : (joint P).avg f ≤ 1 := by
    apply le_trans _ ((joint P).avg_const 1).le
    apply Law.avg_le
    intro x; unfold f label; split_ifs <;> norm_num
  have l : (joint P).avg g ≤ w^2 := by
    apply (cov P i s t ps pt).trans
    apply mul_le_of_le_one_right (sq_nonneg _)
    exact mul_le_one₀ (by exact_mod_cast common) pp pl
  exact (mul_le_mul_of_nonneg_left l a).trans (mul_le_of_le_one_left (sq_nonneg _) b)

theorem avg_noise (e : ∀ j ∈ U, ∀ x ∈ S j, (P x).w i = p)
    (pw : ∀ j ∈ U, w*(S j).card*p = 1)
    (no : ∀ j ∈ U, Disjoint U (S j))
    (one : ∀ j ∈ U, ∀ k ∈ U, j ≠ k → (S j ∩ S k).card ≤ 1)
    (pp : 0 ≤ p) (pl : p ≤ 1) (wp : 0 < w) (deg : (U.card:ℝ)*w ≤ q) :
    (joint P).avg (fun z => |∑ j ∈ U, noise i S w j z|) ≤ 1+q+q^2 := by
  have point (j) (hj : j ∈ U) (k) (hk : k ∈ U) :
      (joint P).avg (fun z => noise i S w j z * noise i S w k z) ≤
        (if j=k then w else 0) + w^2 := by
    by_cases eq : j=k
    · subst k
      rw [if_pos rfl]
      apply le_trans _ (le_add_of_nonneg_right (sq_nonneg w))
      apply le_trans _ (var P i (e j hj) (pw j hj))
      apply Law.avg_le
      intro z
      unfold noise label
      split <;> simp [pow_two,mul_self_nonneg]
    rw [if_neg eq,zero_add]
    have ss : ({j,k}:Finset V) ⊆ U := insert_subset hj (singleton_subset_iff.mpr hk)
    have dis : Disjoint ({j,k}:Finset V) (S j ∪ S k) :=
      (disjoint_union_right.mpr ⟨no j hj,no k hk⟩).mono_left ss
    exact paired dis (e _ hj) (e _ hk) (pw _ hj) (pw _ hk) pp pl (one _ hj _ hk eq)
  have sq : (joint P).avg (fun z => (∑ j ∈ U, noise i S w j z)^2) ≤ q+q^2 := by
    simp only [pow_two,sum_mul_sum,sum_avg]
    apply le_trans (sum_le_sum (fun j hj => sum_le_sum (point j hj))) _
    simp only [sum_add_distrib,sum_ite_eq,sum_const,nsmul_eq_mul]
    rw [sum_ite_of_true (fun j hj => hj),sum_const,nsmul_eq_mul]
    exact add_le_add deg (by
      have v := pow_le_pow_left₀ (show (0:ℝ) ≤ U.card*w by positivity) deg 2
      nlinarith)
  have b := abs_bound (joint P) _ 1 (by norm_num) sq
  rw [div_one,← add_assoc] at b
  exact b

def raw (i : X) (U : Finset V) (S : V → Finset V) (w : ℝ) (j : V) (z : V → X) :=
  w*label i z j*(1-diff i U w z-diff i (S j) w z)

omit [Fintype V] [Fintype X] in
theorem raw_eq (i : X) (U : Finset V) (S : V → Finset V) (w : ℝ) (z : V → X) :
    ∑ j ∈ U, raw i U S w j z =
      1-(diff i U w z)^2-w*∑ j ∈ U, noise i S w j z := by
  have a (j) : raw i U S w j z = w * (label i z j * (1 - diff i U w z)) - w * noise i S w j z :=
    by unfold raw noise;ring
  simp only [a,sum_sub_distrib,← mul_sum,← sum_mul]
  unfold diff
  ring

theorem avg_corrected {a : ℝ}
    (select : ∀ x ∈ U, (P x).w i = a) (sel : w*U.card*a=1)
    (e : ∀ j ∈ U, ∀ x ∈ S j, (P x).w i = p)
    (pw : ∀ j ∈ U, w*(S j).card*p = 1)
    (no : ∀ j ∈ U, Disjoint U (S j))
    (one : ∀ j ∈ U, ∀ k ∈ U, j ≠ k → (S j ∩ S k).card ≤ 1)
    (pp : 0 ≤ p) (pl : p ≤ 1) (wp : 0 < w) (deg : (U.card:ℝ)*w ≤ q) :
    (joint P).avg (fun z => |(∑ j ∈ U, max 0 (raw i U S w j z)) - 1|) ≤
      w*(2+5*q+q^2) := by
  let d (z : V → X) := diff i U w z
  let f (j : V) (z : V → X) := w*(2*d z^2+2*(diff i (S j) w z)^2)
  have bd (j : V) (z : V → X) :
      max 0 (raw i U S w j z) - raw i U S w j z ≤ f j z := by
    let y := diff i (S j) w z
    have a : d z + y - 1 ≤ 2*d z^2+2*y^2 :=
      by nlinarith [sq_nonneg (d z-y),sq_nonneg (d z+y-1)]
    by_cases g : 0 ≤ raw i U S w j z
    · rw [max_eq_right g,sub_self]
      unfold f;positivity
    rw [max_eq_left (le_of_not_ge g)]
    unfold raw label f
    split
    · change 0-w*1*(1-d z-y) ≤ w*(2*d z^2+2*y^2)
      nlinarith [mul_le_mul_of_nonneg_left a wp.le]
    · simp only [mul_zero,zero_mul,sub_zero]; positivity
  let F (z : V → X) := ∑ j ∈ U, noise i S w j z
  have step (z : V → X) :
      |(∑ j ∈ U, max 0 (raw i U S w j z)) - 1| ≤
        d z^2 + w*|F z| + ∑ j ∈ U, f j z := by
    have up := sum_le_sum (s:=U) (fun j _ => bd j z)
    rw [sum_sub_distrib,raw_eq] at up
    have lo := sum_le_sum (s:=U) (fun j _ => le_max_right (0:ℝ) (raw i U S w j z))
    rw [raw_eq] at lo
    change _ ≤ (diff i U w z)^2 + w*|∑ j ∈ U, noise i S w j z| + _
    have nn : 0 ≤ ∑ j ∈ U, f j z := sum_nonneg (by intro j _;unfold f;positivity)
    have val := mul_le_mul_of_nonneg_left (le_abs_self (F z)) wp.le
    have neg := mul_le_mul_of_nonneg_left (neg_le_abs (F z)) wp.le
    unfold F at val neg
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (diff i U w z)]
  have d2 : (joint P).avg (fun z => (d z)^2) ≤ w := var P i select sel
  have each (j) (hj : j ∈ U) : (joint P).avg (f j) ≤ 4*w^2 := by
    unfold f
    rw [Law.avg_scale,Law.avg_add,Law.avg_scale,Law.avg_scale]
    have z := var P i (e j hj) (pw j hj)
    nlinarith [mul_le_mul_of_nonneg_left d2 wp.le,mul_le_mul_of_nonneg_left z wp.le]
  have total := sum_le_card_nsmul U (fun j => (joint P).avg (f j)) (4*w^2) each
  rw [nsmul_eq_mul] at total
  have noiz := avg_noise e pw no one pp pl wp deg
  apply ((joint P).avg_le step).trans
  rw [Law.avg_add,Law.avg_add,Law.avg_scale,sum_avg]
  unfold F
  linarith [mul_le_mul_of_nonneg_left noiz wp.le,mul_le_mul_of_nonneg_left deg wp.le]
end Moment
