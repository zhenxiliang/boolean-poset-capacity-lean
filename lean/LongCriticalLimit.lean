import LongCriticalPacking
import LongAlternative

/-! Limits of the critical copy counts and of their actual capacities,
with the finite matching theorem separated from the continuous analysis. -/
namespace LongChains.Critical
open Real Filter Finset SymmetricChains BooleanExtensions Blocks
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 850000
variable {K : ℕ → ℕ} {c : ℝ}

def Window (K : ℕ → ℕ) (c : ℝ) := Tendsto (fun n => (K n:ℝ)/√(n:ℝ)) atTop (𝓝 c)

theorem Window.add (h : Window K c) (t : ℕ) :
    Window (fun n => K (n+t)) c := by
  have b := (tendsto_const_nhds.div_atTop (a:=(t:ℝ)) tendsto_natCast_atTop_atTop).const_add 1
  rw [add_zero] at b
  have e := (Tendsto.comp (show Tendsto _ _ _ from h) (tendsto_add_atTop_nat t)).mul b.sqrt
  rw [sqrt_one,mul_one] at e
  apply e.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply]
  have id : (1:ℝ) + t/(n:ℝ) = ((n+t:ℕ):ℝ)/n := by push_cast; field_simp
  rw [id,sqrt_div (by positivity)]
  field_simp

theorem row_limits (discrete : DiscreteClaim) (pc : 0 < c) (kc : Window K c) :
    Tendsto (fun n => stdRatio n (K n)) atTop (𝓝 (F c)) ∧
    Tendsto (fun n => scaleRows n (K n)) atTop (𝓝 (F c)) := by
  have comp : ∀ᶠ n in atTop, stdRatio n (K n) ≤ scaleRows n (K n) := by
    filter_upwards [eventually_pos pc kc,eventually_ge_atTop 1] with n p pn
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (standard_le_max pn p)) (width_pos _).le
  constructor
  · apply tendsto_order.mpr
    refine ⟨fun _ h => standard_lower_limit discrete pc kc h,?_⟩
    intro y hy
    filter_upwards [comp,upper pc kc hy] with n a b
    exact lt_of_le_of_lt a b
  · apply tendsto_order.mpr
    refine ⟨?_,fun _ h => upper pc kc h⟩
    intro y hy
    filter_upwards [comp,standard_lower_limit discrete pc kc hy] with n a b
    exact lt_of_lt_of_le b a

def fill (N k M : ℕ) := (k:ℝ)*M/2^N
def density (c : ℝ) := √(2/π)*c*F c

theorem density_pos (pc : 0 < c) : 0 < density c :=
  mul_pos (mul_pos (by positivity) pc) (F_positive pc)

theorem fill_limit {M : ℕ → ℕ} (kc : Window K c)
    (m : Tendsto (fun N => (M N:ℝ)/width N) atTop (𝓝 (F c))) :
    Tendsto (fun N => fill N (K N) (M N)) atTop (𝓝 (density c)) := by
  apply ((width_limit.mul kc).mul m).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have := width_pos n
  rw [ratio,fill]
  field_simp; ring

theorem standard_fill (discrete : DiscreteClaim) (pc : 0 < c) (kc : Window K c) :
    Tendsto (fun n => fill n (K n) (standardMax n (K n))) atTop (𝓝 (density c)) :=
  fill_limit kc (row_limits discrete pc kc).1

theorem forbidden_fill (discrete : DiscreteClaim) (pc : 0 < c) (kc : Window K c) :
    Tendsto (fun n => fill n (K n) (forbidden n (K n))) atTop (𝓝 (density c)) := by
  have t := ((row_limits discrete pc kc).2).add
    (tendsto_const_nhds.div_atTop (a:=(1:ℝ)) width_grows)
  rw [add_zero] at t
  apply fill_limit kc
  exact t.congr' (Eventually.of_forall fun n => by
    dsimp only
    rw [scaleRows,forbidden,Nat.cast_add,Nat.cast_one,add_div])

theorem loss_limit {M : ℕ → ℕ}
    (m : Tendsto (fun n => fill n (K n) (M n)) atTop (𝓝 (density c))) :
    Tendsto (fun n => 1-Lambda (index 0 (K n) (M n) 0 false)/(2:ℝ)^(n+1))
      atTop (𝓝 (1-density c)) := by
  have h := (m.const_sub 1).sub
    (tendsto_const_nhds.div_atTop (a:=(2:ℝ))
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall fun n => by
    dsimp only
    rw [original_lambda,fill,pow_succ]; ring)

theorem critical_loss (discrete : DiscreteClaim) (pc : 0 < c) (kc : Window K c) :
    Tendsto (fun n => 1 - Lambda (index 0 (K n) (maxRows (n+1) (K n)) 0 false)/(2:ℝ)^(n+1))
      atTop (𝓝 (1-√(2/π)*c*F c)) :=
  loss_limit (fill_limit kc (row_limits discrete pc kc).2)

#print axioms row_limits
#print axioms critical_loss
end
end LongChains.Critical
