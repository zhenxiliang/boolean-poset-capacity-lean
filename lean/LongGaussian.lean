import LongClipped
import LongTruncation

/-! Identification of the Gaussian quantities with their Lebesgue integrals.
This also turns the cutoff estimate into the explicit integral inequality. -/
namespace LongChains.Critical
open Real Filter MeasureTheory
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {f : ℝ → ℝ} {b t z : ℝ}

theorem exhaustion (c : Continuous f) (nn : ∀ x, 0 ≤ f x)
    (l r : ℕ → ℝ) (le : ∀ n, l n ≤ r n)
    (inc : Monotone (fun n => Set.Ioc (l n) (r n))) {S : Set ℝ}
    (cover : ⋃ n, Set.Ioc (l n) (r n) = S)
    (lim : Tendsto (fun n => ∫ x in l n..r n, f x) atTop (𝓝 b)) :
    IntegrableOn f S ∧ (∫ x in S, f x) = b := by
  let U := fun n => Set.Ioc (l n) (r n)
  obtain ⟨d,hd⟩ := lim.bddAbove_range
  have int : IntegrableOn f (⋃ n, U n) := by
    refine ⟨c.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall nn)).mpr ?_⟩
    rw [setLIntegral_iUnion_of_directed _ inc.directed_le]
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r:=d))
    apply iSup_le
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal c.integrableOn_Ioc (Eventually.of_forall nn),
      ← intervalIntegral.integral_of_le (le n)]
    exact ENNReal.ofReal_le_ofReal (hd ⟨n,rfl⟩)
  have h := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc) inc int
  have eq := tendsto_nhds_unique (lim.congr (f₂:=fun n => ∫ x in U n, f x)
    (fun n => intervalIntegral.integral_of_le (le n))) h
  rw [←cover]
  exact ⟨int,eq.symm⟩

theorem ray (c : Continuous f) (nn : ∀ x, 0 ≤ f x)
    (lim : Tendsto (fun n : ℕ => ∫ x in z..z+n, f x) atTop (𝓝 b)) :
    (∫ x in Set.Ici z, f x) = b := by
  have inc : Monotone (fun n : ℕ => Set.Ioc z (z+n)) :=
    fun _ _ h _ hx => ⟨hx.1,hx.2.trans (add_le_add le_rfl (Nat.cast_le.mpr h))⟩
  have cover : ⋃ n : ℕ, Set.Ioc z (z+n) = Set.Ioi z := by
    ext x
    rw [Set.mem_iUnion,Set.mem_Ioi]
    constructor
    · rintro ⟨_,hx⟩; exact hx.1
    · intro hx; exact ⟨⌈x-z⌉₊,hx,by linarith [Nat.le_ceil (x-z)]⟩
  rw [integral_Ici_eq_integral_Ioi]
  exact (exhaustion c nn (fun _ => z) (fun n => z+n) (by intro n; simp) inc cover lim).2

theorem tail_integral (z : ℝ) : T z = ∫ x in Set.Ici z, A x := by
  symm
  apply ray A_cont (fun x => (A_pos x).le)
  have s := (tail_zero.comp (tendsto_atTop_add_const_left atTop z
    tendsto_natCast_atTop_atTop)).const_sub (T z)
  rw [sub_zero] at s
  exact s.congr (fun n => by dsimp [T]; rw [← area_add A_cont]; ring)

def profile (z x : ℝ) := exp (-z*x - x^2/2)

theorem profile_eq (z x : ℝ) : profile z x = A (z+x)/A z := by
  rw [profile,A,A,←exp_sub]
  congr 1
  ring

theorem R_integral (z : ℝ) : R z = ∫ x in Set.Ici (0:ℝ), profile z x := by
  symm
  have c : Continuous (profile z) := by
    simp_rw [show profile z = fun x => A (z+x)/A z from funext (profile_eq _)]
    exact (A_cont.comp (continuous_const.add continuous_id)).div_const _
  apply ray c (fun x => (exp_pos _).le)
  have s := ((tail_zero.comp (tendsto_atTop_add_const_left atTop z
    tendsto_natCast_atTop_atTop)).const_sub (T z)).div_const (A z)
  rw [sub_zero] at s
  apply s.congr
  intro n
  simp only [profile_eq,zero_add,Function.comp_apply]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_add_left,add_zero,←area_add A_cont]
  unfold T
  ring

def gaussian (x : ℝ) := exp (-2*x^2)

theorem J_integral (ht : 0 < t) :
    Integrable (fun x => min t (gaussian x)) ∧ J t = ∫ x, min t (gaussian x) := by
  let f := fun x => clip t (2*x)
  have c : Continuous f := (clip_cont t).comp (continuous_const.mul continuous_id)
  have nn : ∀ x, 0 ≤ f x := fun _ => le_min (A_pos _).le ht.le
  have sym (x) : f (-x) = f x := by simp [f,clip,A]
  have eq : (fun x => min t (gaussian x)) = f := by
    funext x
    unfold f clip gaussian A
    rw [min_comm]
    exact congrArg (fun u => min (exp u) t) (by ring)
  have inc : Monotone (fun n : ℕ => Set.Ioc (-(n:ℝ)) (n:ℝ)) :=
    fun _ _ h _ hx => ⟨lt_of_le_of_lt (neg_le_neg (Nat.cast_le.mpr h)) hx.1,
      le_trans hx.2 (Nat.cast_le.mpr h)⟩
  have all : ⋃ n : ℕ, Set.Ioc (-(n:ℝ)) (n:ℝ) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
    obtain ⟨n,h⟩ := exists_nat_gt |x|
    exact ⟨n,(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
  have lim : Tendsto (fun n : ℕ => ∫ x in -(n:ℝ)..n, f x) atTop (𝓝 (J t)) := by
    have top : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith [Nat.cast_nonneg (α:=ℝ) n])
        tendsto_natCast_atTop_atTop
    have h := (tail_zero.comp top).const_sub (J t)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [top.eventually (eventually_ge_atTop (level t))] with n hn
    have even : (∫ x in -(n:ℝ)..0, f x) = ∫ x in (0:ℝ)..n, f x := by
      simpa only [sym,neg_zero] using
        (intervalIntegral.integral_comp_neg (a:=0) (b:=(n:ℝ)) f).symm
    have sub : (∫ x in (0:ℝ)..n, f x) = (2:ℝ)⁻¹ * area (clip t) (2*n) := by
      simpa only [mul_zero,smul_eq_mul] using intervalIntegral.integral_comp_mul_left
        (a:=0) (b:=(n:ℝ)) (clip t) (by norm_num : (2:ℝ) ≠ 0)
    rw [←intervalIntegral.integral_add_adjacent_intervals (b:=0)
      (c.intervalIntegrable _ _) (c.intervalIntegrable _ _),even,sub,area_clip ht hn]
    dsimp only [Function.comp_apply]
    ring
  obtain ⟨int,ev⟩ := exhaustion c nn _ _ (by intro n; exact neg_le_self (by positivity)) inc all lim
  rw [integrableOn_univ] at int
  rw [MeasureTheory.setIntegral_univ] at ev
  rw [eq]
  exact ⟨int,ev.symm⟩

#print axioms tail_integral
#print axioms R_integral
#print axioms J_integral
end
end LongChains.Critical
