import TenEntropy
open Real Filter
open scoped Topology
noncomputable section
namespace Boxes
set_option maxHeartbeats 1400000

def rate (n z : ℕ) : ℝ := log (z:ℝ) / (n:ℝ)
def rate2 (n z : ℕ) : ℝ := logb 2 (z:ℝ) / (n:ℝ)
def entropy (p : ℝ) := binEntropy p / log 2

theorem log_two : 0 < log 2 := log_pos (by norm_num)

theorem rate_conv (n z) : rate n z = rate2 n z * log 2 := by
  unfold rate rate2 logb
  rw [div_right_comm,div_mul_cancel₀ _ log_two.ne']

theorem rate_add {n a b : ℕ} (pa : 0 < a) (pb : 0 < b) :
    rate n (a*b) = rate n a + rate n b := by
  rw [rate,Nat.cast_mul,log_mul (by positivity) (by positivity),add_div];rfl

theorem rate_mono {a b : ℕ} (n) (pa : 0 < a) (e : a ≤ b) : rate n a ≤ rate n b :=
  div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr pa) (Nat.cast_le.mpr e)) (by positivity)

theorem rate_large {n a b : ℕ} (pb : 0 < b) (e : rate n b < rate n a) : b < a := by
  by_contra! le
  by_cases p : 0 < a
  · exact (not_lt_of_ge (rate_mono n p le)) e
  have t : a = 0 := by omega
  have z : (1:ℝ) ≤ b := by exact_mod_cast pb
  have nn : 0 ≤ rate n b := div_nonneg (log_nonneg z) (by positivity)
  rw [t,show rate n 0 = 0 by simp [rate]] at e
  exact (not_lt_of_ge nn) e

theorem log_error {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => log ((n j:ℝ)+1) / n j) atTop (𝓝 0) := by
  have up : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have b := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp up)
  have a := (tendsto_const_nhds (x:=log 2)).div_atTop up
  have y : Tendsto (fun i => log 2 / n i + log (n i:ℝ) / n i) atTop (𝓝 0) := by
    simpa using a.add b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds y
  · exact Eventually.of_forall fun i => div_nonneg (log_nonneg (by simp)) (by positivity)
  · filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
    have c : (1:ℝ) ≤ n i := by exact_mod_cast hi
    rw [← add_div,← log_mul (by norm_num) (by linarith)]
    exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by linarith)) (by positivity)

theorem rates {n k : ℕ → ℕ} {a : ℝ} (hn : Tendsto n atTop atTop)
    (ha : 0 < a) (hb : a < 1/2)
    (lim : Tendsto (fun i => (k i:ℝ) / (n i:ℝ)) atTop (𝓝 a)) :
    Tendsto (fun i => rate (n i) ((n i).choose (k i))) atTop (𝓝 (binEntropy a)) ∧
    Tendsto (fun i => rate (n i) (tail (n i) (k i+1))) atTop (𝓝 (binEntropy a)) := by
  have inner := (binEntropy_continuous.tendsto a).comp lim
  have el := log_error hn
  have low := inner.sub el
  have high := inner.add el
  rw [sub_zero] at low
  rw [add_zero] at high
  have bounds : ∀ᶠ i in atTop, (0 < k i ∧ k i ≤ n i/2 ∧ 0 < n i) := by
    filter_upwards [lim.eventually_const_lt ha,lim.eventually_lt_const hb,
      hn.eventually (eventually_gt_atTop 0)] with i l h p
    have pp : (0:ℝ) < n i := Nat.cast_pos.mpr p
    rw [lt_div_iff₀ pp,zero_mul] at l
    rw [div_lt_iff₀ pp] at h
    have a : 2*k i < n i := by exact_mod_cast (show 2*(k i:ℝ) < n i by linarith)
    exact ⟨Nat.cast_pos.mp l,by omega,p⟩
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low inner
    · filter_upwards [bounds] with i e
      have p : (0:ℝ) < n i := Nat.cast_pos.mpr e.2.2
      dsimp [Function.comp_def,rate]
      rw [le_div_iff₀ p,sub_mul,div_mul_cancel₀ _ p.ne',mul_comm (binEntropy _)]
      exact (entropy_bounds e.1 (by omega : k i < n i)).1
    · filter_upwards [bounds] with i e
      have p : (0:ℝ) < n i := Nat.cast_pos.mpr e.2.2
      dsimp [Function.comp_def,rate]
      rw [div_le_iff₀ p,mul_comm (binEntropy _)]
      exact (entropy_bounds e.1 (by omega : k i < n i)).2
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    · filter_upwards [bounds] with i e
      have p : (0:ℝ) < n i := Nat.cast_pos.mpr e.2.2
      dsimp [Function.comp_def,rate]
      rw [le_div_iff₀ p,sub_mul,div_mul_cancel₀ _ p.ne',mul_comm (binEntropy _)]
      exact (partial_bounds e.1 e.2.1).1
    · filter_upwards [bounds] with i e
      have p : (0:ℝ) < n i := Nat.cast_pos.mpr e.2.2
      dsimp [Function.comp_def,rate]
      rw [div_le_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne',mul_comm (binEntropy _)]
      exact (partial_bounds e.1 e.2.1).2

def cut (a : ℝ) (l : ℕ) := ⌊2*a*l⌋₊

theorem cut_ratio {a : ℝ} (p : 0 < a) :
    Tendsto (fun l => (cut a l:ℝ)/l) atTop (𝓝 (2*a)) := by
  have low := tendsto_const_nhds (x:=2*a) |>.sub
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  rw [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with i hi
    have c : (0:ℝ) < i := Nat.cast_pos.mpr hi
    rw [le_div_iff₀ c,sub_mul,div_mul_cancel₀ _ c.ne']
    unfold cut;linarith [Nat.lt_floor_add_one (2*a*i)]
  · filter_upwards [eventually_gt_atTop 0] with i hi
    rw [div_le_iff₀ (Nat.cast_pos.mpr hi)]
    exact Nat.floor_le (by positivity)

theorem cut_good {a : ℝ} (p : 0 < a) (q : a < 1/4) :
    ∀ᶠ l in atTop, 0 < cut a l ∧ cut a l < l := by
  have f := cut_ratio p
  filter_upwards [f.eventually_const_lt (show 0 < 2*a by linarith),
    f.eventually_lt_const (show 2*a < 1 by linarith),eventually_gt_atTop 0] with i x y z
  have v : (0:ℝ) < i := Nat.cast_pos.mpr z
  rw [lt_div_iff₀ v,zero_mul] at x
  rw [div_lt_iff₀ v,one_mul] at y
  exact ⟨Nat.cast_pos.mp x,Nat.cast_lt.mp y⟩

theorem cut_other {a : ℝ} (p : 0 < a) (q : a < 1/4) :
    Tendsto (fun l => ((l-cut a l:ℕ):ℝ)/((2*l:ℕ):ℝ)) atTop (𝓝 (1/2-a)) := by
  have y := ((tendsto_const_nhds (x:=(1:ℝ))).sub (cut_ratio p)).div_const 2
  rw [show (1-2*a)/2 = 1/2-a by ring] at y
  apply y.congr'
  filter_upwards [cut_good p q] with l h
  have lp : (0:ℝ) < l := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_sub h.2.le,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring_nf
  all_goals simp

end Boxes
