import LongNormal
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Radial Gaussian integrals and elementary upper and lower sums. -/
namespace LongChains.Critical
open Real Finset SymmetricChains Filter intervalIntegral
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 900000
variable {N d : ℕ} {w x y : ℝ}

def area (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t
def T (x : ℝ) := (√(2/π))⁻¹ - area A x
def R (x : ℝ) := T x / A x

theorem A_cont : Continuous A :=
  ((continuous_id.pow 2).div_const _).neg.rexp

theorem area_deriv {f : ℝ → ℝ} (c : Continuous f) (x : ℝ) :
    HasDerivAt (area f) (f x) x :=
  integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem area_cont {f : ℝ → ℝ} (c : Continuous f) : Continuous (area f) :=
  continuous_iff_continuousAt.mpr fun _ => (area_deriv c _).continuousAt

theorem area_add {f : ℝ → ℝ} (c : Continuous f) (x y : ℝ) :
    area f y - area f x = ∫ t in x..y, f t := by
  exact sub_eq_iff_eq_add'.mpr
    (integral_add_adjacent_intervals (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)).symm

theorem T_cont : Continuous T := continuous_const.sub (area_cont A_cont)

@[simp] theorem area_zero (f : ℝ → ℝ) : area f 0 = 0 := by simp [area]

theorem rectangles {f : ℝ → ℝ} (c : Continuous f)
    (le : ∀ x y, 0 ≤ x → x ≤ y → f y ≤ f x) (hx : 0 ≤ x) (h : x ≤ y) :
    (y-x)*f y ≤ area f y - area f x ∧ area f y - area f x ≤ (y-x)*f x := by
  rw [area_add c]
  have lo := integral_mono_on (f:=fun _ => f y) (μ:=MeasureTheory.volume) h
    (continuous_const.intervalIntegrable _ _) (c.intervalIntegrable _ _)
    (fun t ht => le t y (hx.trans ht.1) ht.2)
  have hi := integral_mono_on (g:=fun _ => f x) (μ:=MeasureTheory.volume) h
    (c.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    (fun t ht => le x t hx ht.1)
  rw [integral_const,smul_eq_mul] at lo hi
  exact ⟨lo,hi⟩

theorem riemann {f : ℝ → ℝ} (c : Continuous f)
    (le : ∀ x y, 0 ≤ x → x ≤ y → f y ≤ f x) (pos : ∀ x, 0 ≤ f x) (one : f 0 ≤ 1)
    (hw : 0 ≤ w) (d : ℕ) :
    area f (d*w) - w ≤ ∑ j ∈ range d, w*f (((j:ℝ)+1)*w) ∧
    |(∑ j ∈ range d, w*f (j*w)) - area f (d*w)| ≤ w := by
  let L (j : ℕ) := w*f (j*w)
  let D (j : ℕ) := area f (j*w)
  have bounds (j : ℕ) : L (j+1) ≤ D (j+1) - D j ∧ D (j+1) - D j ≤ L j := by
    unfold L D
    rw [Nat.cast_succ]
    have p := rectangles c le (show 0 ≤ (j:ℝ)*w by positivity)
      (show (j:ℝ)*w ≤ (j+1)*w by linarith)
    rw [show (j+1:ℝ)*w - j*w = w by ring] at p
    exact p
  have h := sum_le_sum (s:=range d) fun j _ => (bounds j).1
  have t := sum_le_sum (s:=range d) fun j _ => (bounds j).2
  rw [sum_range_sub,show D 0 = 0 by simp [D],sub_zero] at h t
  have s := sum_range_sub' L d
  rw [sum_sub_distrib] at s
  have e : L 0 ≤ w := by simpa [L] using mul_le_mul_of_nonneg_left one hw
  have u : 0 ≤ L d := mul_nonneg hw (pos _)
  have r : (∑ j ∈ range d, w*f (((j:ℝ)+1)*w)) = ∑ j ∈ range d, L (j+1) := by simp [L]
  rw [r]
  change D d - w ≤ _ ∧ |(∑ j ∈ range d, L j) - D d| ≤ w
  rw [abs_le]
  constructor
  · linarith only [s,e,t,u]
  · constructor <;> linarith only [s,e,t,u,h,hw]

theorem central_add (fit : d ≤ N) :
    middle N (d+1) = middle N d + layer N d := by
  unfold middle RankCut.band layer
  have eq : start N (d+1) = (N-d)/2 := by unfold start; omega
  rw [eq]
  have h : start N d = (N-d)/2 ∨ start N d = (N-d)/2+1 := by unfold start; omega
  rcases h with l|l
  · have e : N-(N-d)/2 = (N-d)/2+d := by unfold start at l; omega
    rw [l,←add_assoc,sum_Ico_succ_top (by omega),←e,Nat.choose_symm (by omega)]
  · rw [show (N-d)/2+(d+1) = (N-d)/2+1+d by omega,
      sum_eq_sum_Ico_succ_bot (by omega),l,add_comm]

theorem layer_sum (fit : d ≤ N+1) : middle N d = ∑ i ∈ range d, layer N i := by
  induction d with
  | zero => simp [middle,RankCut.band]
  | succ d ih => rw [central_add (by omega),sum_range_succ,ih (by omega)]

#print axioms riemann
#print axioms layer_sum
end
end LongChains.Critical
