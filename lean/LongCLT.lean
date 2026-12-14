import LongIntegral

/-! Convergence of the normalized complement of a moving central band. -/
namespace LongChains.Critical
open Real Finset SymmetricChains Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {N d : ℕ} {B z : ℝ}

def mass (N d : ℕ) := (middle N d:ℝ)/width N/√(N:ℝ)
def tail (N d : ℕ) := (tails N d:ℝ)/width N/√(N:ℝ)
def total (N : ℕ) := (2:ℝ)^N/width N/√(N:ℝ)

theorem width_pos (N : ℕ) : (0:ℝ) < width N := by
  exact_mod_cast Nat.choose_pos (show N/2 ≤ N by omega)

theorem total_tends : Tendsto total atTop (𝓝 (√(2/π))⁻¹) := by
  have t := width_limit.inv₀ (by positivity)
  exact t.congr' (Eventually.of_forall fun n => by simp [ratio,total,div_eq_mul_inv,mul_comm])

theorem short_band (_hb : 0 ≤ B) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, (d:ℝ)/√(N:ℝ) ≤ B → d ≤ N := by
  filter_upwards [sqrt_top.eventually (eventually_ge_atTop B),eventually_ge_atTop 1]
    with N high pos
  intro d hd
  rw [div_le_iff₀ (by positivity)] at hd
  have x := hd.trans (mul_le_mul_of_nonneg_right high (sqrt_nonneg (N:ℝ)))
  rw [mul_self_sqrt (by positivity)] at x
  exact_mod_cast x

theorem central_error (hb : 0 ≤ B) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, (d:ℝ)/√(N:ℝ) ≤ B →
      |mass N d - area A (d/√(N:ℝ))| ≤ B*error (B+1) N + 1/√(N:ℝ) := by
  filter_upwards [uniform_local hb,short_band hb,eventually_ge_atTop 1] with N approx fit pos
  intro d hd
  let w := 1/√(N:ℝ)
  have pw : 0 ≤ w := by unfold w; positivity
  let Y (i : ℕ) := w*A ((i:ℝ)*w)
  let X (i : ℕ) := w*((layer N i:ℝ)/width N)
  have q := (riemann A_cont (fun _ _ => A_mono) (fun _ => (A_pos _).le)
    (A_one 0) pw d).2
  have e : (d:ℝ)*w = d/√(N:ℝ) := by unfold w; ring
  rw [e] at q
  have s : mass N d = ∑ i ∈ range d, X i := by
    have v := layer_sum (show d ≤ N+1 from (fit d hd).trans (Nat.le_succ _))
    simp only [X,mass,v,Nat.cast_sum,←mul_sum,←sum_div,w]
    ring
  have near (i : ℕ) (hi : i ∈ range d) : |X i - Y i| ≤ w*error (B+1) N := by
    have small : (i:ℝ) ≤ B*√(N:ℝ) :=
      (Nat.cast_le.mpr (mem_range.mp hi).le).trans ((div_le_iff₀ (by positivity)).mp hd)
    unfold X Y
    rw [←mul_sub,abs_mul,abs_of_nonneg pw,show (i:ℝ)*w = i/√(N:ℝ) by unfold w; ring]
    exact mul_le_mul_of_nonneg_left (approx i small) pw
  have u := (abs_sum_le_sum_abs (fun i => X i - Y i) (range d)).trans (sum_le_sum near)
  rw [sum_sub_distrib, sum_const,card_range,nsmul_eq_mul,←mul_assoc,e] at u
  rw [s]
  apply le_trans (abs_sub_le _ (∑ i ∈ range d, Y i) _)
  exact add_le_add (u.trans (mul_le_mul_of_nonneg_right hd
    (by unfold error; positivity))) q

variable {D : ℕ → ℕ}

theorem eventual_fit (hz : 0 ≤ z)
    (conv : Tendsto (fun n => (D n:ℝ)/√(n:ℝ)) atTop (𝓝 z)) :
    ∀ᶠ n in atTop, D n ≤ n := by
  filter_upwards [short_band (show 0 ≤ z+1 by linarith),
    conv.eventually_lt_const (show z < z+1 by linarith)] with N fit l
  exact fit _ l.le

theorem mass_tends (hz : 0 ≤ z)
    (conv : Tendsto (fun n => (D n:ℝ)/√(n:ℝ)) atTop (𝓝 z)) :
    Tendsto (fun n => mass n (D n)) atTop (𝓝 (area A z)) := by
  have a := ((area_cont A_cont).tendsto z).comp conv
  have b := ((error_tends (z+1+1)).const_mul (z+1)).add
    (tendsto_const_nhds.div_atTop (a:=(1:ℝ)) sqrt_top)
  rw [mul_zero,zero_add] at b
  have lo := a.sub b
  have hi := a.add b
  rw [sub_zero] at lo
  rw [add_zero] at hi
  have inc := central_error (show 0 ≤ z+1 by linarith)
  have less := conv.eventually_lt_const (show z < z+1 by linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [inc,less] with N e l
    dsimp
    linarith only [(abs_le.mp (e _ l.le)).1]
  · filter_upwards [inc,less] with N e l
    dsimp
    linarith only [(abs_le.mp (e _ l.le)).2]

theorem tail_tends (hz : 0 ≤ z)
    (conv : Tendsto (fun n => (D n:ℝ)/√(n:ℝ)) atTop (𝓝 z)) :
    Tendsto (fun n => tail n (D n)) atTop (𝓝 (T z)) := by
  apply (total_tends.sub (mass_tends hz conv)).congr'
  filter_upwards [eventual_fit hz conv] with N fit
  rw [total,mass,tail,tails,Nat.cast_sub (middle_le (by omega)),Nat.cast_pow,Nat.cast_ofNat,
    sub_div,sub_div]

def radius (z : ℝ) (N : ℕ) := ⌊z*√(N:ℝ)⌋₊

theorem radius_tends (hz : 0 ≤ z) :
    Tendsto (fun n => (radius z n:ℝ)/√(n:ℝ)) atTop (𝓝 z) := by
  have a := (tendsto_const_nhds.div_atTop (a:=(1:ℝ)) sqrt_top).const_sub z
  rw [sub_zero] at a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [sub_le_iff_le_add,←add_div,le_div_iff₀ (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)

#print axioms tail_tends
end
end LongChains.Critical
