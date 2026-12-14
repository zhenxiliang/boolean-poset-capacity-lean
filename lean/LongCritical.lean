import LongMills

/-! The phase transition and the support line of the clipped Gaussian integral. -/
namespace LongChains.Critical
open Real Filter
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {x y t c z : ℝ}

theorem T_tangent (hx : 0 ≤ x) (hy : 0 ≤ y) :
    T x + (x-y)*A x ≤ T y := by
  unfold T
  rcases le_total x y with h|h
  · linarith only [(rectangles A_cont (fun _ _ => A_mono) hx h).2]
  · linarith only [(rectangles A_cont (fun _ _ => A_mono) hy h).1]

theorem crossing : ∃! x, 0 < x ∧ R x = x := by
  have p := R_pos (show (0:ℝ) ≤ 0 by norm_num)
  have hi : R (R 0) < R 0 := R_strict (Set.left_mem_Ici) p.le p
  obtain ⟨x,⟨lo,up⟩,eq⟩ := intermediate_value_Icc' p.le
    (R_cont.sub continuous_id).continuousOn
    (show (0:ℝ) ∈ Set.Icc (R (R 0)-id (R 0)) (R 0-id 0) by simp; constructor <;> linarith)
  change R x-x = 0 at eq
  have pos := R_pos lo
  refine ⟨x,⟨by linarith,by linarith⟩,?_⟩
  rintro y ⟨hy,ey⟩
  rcases lt_trichotomy x y with l|l|l
  · have := R_strict lo hy.le l; linarith
  · exact l.symm
  · have := R_strict hy.le lo l; linarith

def critical := crossing.exists.choose
theorem critical_pos : 0 < critical := crossing.exists.choose_spec.1
theorem critical_eq : R critical = critical := crossing.exists.choose_spec.2

theorem below (hc : 0 < c) : c ≤ critical ↔ c ≤ R c := by
  constructor
  · intro h
    have e := R_strict.antitoneOn hc.le critical_pos.le h
    rw [critical_eq] at e
    exact h.trans e
  · intro h
    apply le_of_not_gt
    intro l
    have t := R_strict critical_pos.le hc.le l
    linarith [critical_eq]

theorem above (hc : critical < c) : ∃! z, c < z ∧ z < 2*c ∧ z+R z = 2*c := by
  have pc := critical_pos.trans hc
  have low : R c < c := not_le.mp (mt (below pc).mpr (not_le.mpr hc))
  have hi := R_pos (show 0 ≤ 2*c by positivity)
  have cont : Continuous (fun x : ℝ => x+R x) := continuous_id.add R_cont
  obtain ⟨z,⟨l,u⟩,eq⟩ := intermediate_value_Icc (show c ≤ 2*c by linarith)
    cont.continuousOn (show 2*c ∈ Set.Icc (c+R c) (2*c+R (2*c)) by constructor <;> linarith)
  change z+R z = 2*c at eq
  have zp : 0 < z := pc.trans_le l
  refine ⟨z,⟨l.lt_of_ne (by intro e; subst z; linarith),by linarith [R_pos zp.le],eq⟩,?_⟩
  rintro y ⟨hy,_,ey⟩
  exact rise.injOn (pc.trans hy).le zp.le (ey.trans eq.symm)

def best (c : ℝ) := if h : critical < c then (above h).exists.choose else c

theorem at_large (h : critical < c) : c < best c ∧ best c < 2*c ∧ best c+R (best c) = 2*c := by
  rw [best,dif_pos h]
  exact (above h).exists.choose_spec

theorem at_small (h : c ≤ critical) : best c = c := dif_neg (not_lt.mpr h)

theorem best_mem (hc : 0 < c) : c ≤ best c ∧ best c < 2*c := by
  rcases le_or_gt c critical with h|h
  · rw [at_small h]
    exact ⟨le_rfl,by linarith⟩
  · exact ⟨(at_large h).1.le,(at_large h).2.1⟩

def F (c : ℝ) := T (best c)/(2*c-best c)

theorem F_small (h : c ≤ critical) : F c = T c/c := by
  rw [F,at_small h,show 2*c-c=c by ring]

theorem F_large (h : critical < c) : F c = A (best c) := by
  have e := at_large h
  rw [F,div_eq_iff (by linarith only [e.2.1] : 2*c-best c ≠ 0),
    show 2*c-best c = R (best c) by linarith only [e.2.2],mul_comm,R_mul]

theorem F_positive (hc : 0 < c) : 0 < F c :=
  div_pos (T_pos (hc.le.trans (best_mem hc).1)) (sub_pos.mpr (best_mem hc).2)

theorem F_min (hc : 0 < c) (l : c ≤ z) (u : z < 2*c) : F c ≤ T z / (2*c-z) := by
  rw [le_div_iff₀ (sub_pos.mpr u)]
  rcases le_or_gt c critical with h|h
  · rw [F_small h]
    have low : A c ≤ T c/c := by
      rw [le_div_iff₀ hc,mul_comm]
      exact (le_div_iff₀ (A_pos c)).mp ((below hc).mp h)
    apply le_trans _ (T_tangent hc.le (hc.le.trans l))
    have id : T c / c * c = T c := div_mul_cancel₀ _ hc.ne'
    nlinarith only [id,mul_le_mul_of_nonneg_left low (sub_nonneg.mpr l)]
  · rw [F_large h]
    have e := (at_large h).2.2
    have q := R_mul (best c)
    have p := (hc.le.trans (best_mem hc).1)
    apply le_trans _ (T_tangent p (hc.le.trans l))
    nlinarith only [q,congrArg (fun x => x*A (best c)) e]

theorem F_least (hc : 0 < c) :
    IsLeast ((fun z => T z / (2*c-z)) '' (Set.Ico c (2*c))) (F c) :=
  ⟨⟨best c,best_mem hc,rfl⟩,by rintro _ ⟨z,⟨l,u⟩,rfl⟩; exact F_min hc l u⟩

def level (t : ℝ) := √(-2*log t)
def J (t : ℝ) := t*level t + T (level t)

theorem level_nn (t : ℝ) : 0 ≤ level t := sqrt_nonneg _
theorem level_at (hx : 0 ≤ x) : level (A x) = x := by
  rw [level,A,log_exp,show -2 * -(x^2/2) = x^2 by ring,sqrt_sq hx]

theorem level_eq (ht : 0 < t) (u : t ≤ 1) : A (level t) = t := by
  have l := log_nonpos ht.le u
  rw [A,level,sq_sqrt (by linarith),show -(-2*log t/2)=log t by ring,exp_log ht]

theorem J_at (hx : 0 ≤ x) : J (A x) = A x * (x+R x) := by
  rw [J,level_at hx,mul_add,mul_comm _ (R x),R_mul]

theorem J_min (ht : 0 < t) (hx : 0 ≤ x) : J t ≤ t*x + T x := by
  by_cases u : t ≤ 1
  · have e := T_tangent (level_nn t) hx
    rw [level_eq ht u] at e
    unfold J
    linarith
  · have e : level t = 0 := sqrt_eq_zero_of_nonpos (by
      have := log_nonneg (le_of_not_ge u)
      linarith)
    have p := T_tangent (le_refl 0) hx
    rw [A_zero] at p
    rw [J,e]
    nlinarith

theorem J_scale (ht : 0 < t) {a : ℝ} (ha : 0 < a) (lt : a < 1) :
    a*J t < J (a*t) := by
  have e := J_min ht (level_nn (a*t))
  have pos := T_pos (level_nn (a*t))
  change a*J t < a*t*level (a*t) + T (level (a*t))
  nlinarith only [mul_le_mul_of_nonneg_left e ha.le,mul_lt_mul_of_pos_right lt pos]

#print axioms F_least
#print axioms J_scale
end
end LongChains.Critical
