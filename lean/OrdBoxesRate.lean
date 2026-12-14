import OrdBoxes

/-!
# Choosing exponentially many copies and a shorter common test dimension
-/
namespace OrdRanks.BoxesGap
open Boxes Real Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1100000
variable {α β τ c : ℝ} {b : ℕ → ℕ}

def mult (τ : ℝ) (l : ℕ) := ⌊(2:ℝ)^(τ*(2*l))⌋₊
def short (c : ℝ) (l : ℕ) := ⌊c*l⌋₊

theorem positive (p : 0 < τ) (l : ℕ) : 1 ≤ mult τ l :=
  Nat.floor_pos.mpr (one_le_rpow (by norm_num) (by positivity))

theorem logb2 : logb 2 2 = 1 := div_self Boxes.log_two.ne'

theorem mult_rate (p : 0 < τ) :
    Tendsto (fun l => rate2 (2*l) (mult τ l)) atTop (𝓝 τ) := by
  have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp even_top).const_div_atTop 1
  have a := h.const_sub τ
  rw [sub_zero] at a
  refine a.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with l hl
    have q : (1:ℝ) ≤ mult τ l := by exact_mod_cast positive p l
    have z : (2:ℝ)^(τ*(2*l)) < 2*mult τ l := by
      have w : (2:ℝ)^(τ*(2*l)) < mult τ l + 1 := Nat.lt_floor_add_one _
      linarith
    have s := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) z.le
    rw [logb_rpow (by norm_num) (by norm_num),logb_mul (by norm_num) (by linarith),logb2] at s
    change τ - 1/((2*l:ℕ):ℝ) ≤ logb 2 (mult τ l)/((2*l:ℕ):ℝ)
    rw [sub_le_iff_le_add,←add_div,le_div_iff₀ (by positivity)]
    push_cast
    linarith
  filter_upwards [eventually_gt_atTop 0] with l hl
  have q : (1:ℝ) ≤ mult τ l := by exact_mod_cast positive p l
  have s := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (show 0 < (mult τ l:ℝ) by linarith) (Nat.floor_le (by positivity : 0 ≤ (2:ℝ)^(τ*(2*l))))
  rw [logb_rpow (by norm_num) (by norm_num)] at s
  rw [rate2,div_le_iff₀ (by positivity)]
  push_cast
  exact s

theorem short_rate (p : 0 < c) :
    Tendsto (fun l => (short c l:ℝ)/((2*l:ℕ):ℝ)) atTop (𝓝 (c/2)) := by
  have h := (cut_ratio (show (0:ℝ) < c/2 by positivity)).div_const 2
  rw [show 2*(c/2)=c by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with l hl
  rw [cut,short,show 2*(c/2)=c by ring]
  push_cast
  ring

theorem rate2_mul {n x y : ℕ} (p : 0 < x) (q : 0 < y) :
    rate2 n (x*y) = rate2 n x + rate2 n y := by
  rw [rate2,Nat.cast_mul,logb_mul (by positivity) (by positivity),add_div]
  rfl

theorem rate2_large {n x y : ℕ} (py : 0 < y) (h : rate2 n y < rate2 n x) :
    y < x := by
  apply rate_large (n := n) py
  rw [rate_conv,rate_conv]
  exact mul_lt_mul_of_pos_right h Boxes.log_two

theorem rate2_const (k : ℕ) : Tendsto (fun l => rate2 (2*l) k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp even_top)

theorem power_rate (l k : ℕ) : rate2 (2*l) (2^k) = (k:ℝ)/((2*l:ℕ):ℝ) := by
  rw [rate2,Nat.cast_pow,Nat.cast_ofNat,logb_pow,logb2,mul_one]

theorem size_rate (pb : ∀ l, 1 ≤ b l)
    (lim : Tendsto (fun l => rate2 (2*l) (b l)) atTop (𝓝 α)) (p : 0 < τ) :
    Tendsto (fun l => rate2 (2*l) (2*b l*mult τ l)) atTop (𝓝 (α+τ)) := by
  have t := ((rate2_const 2).add lim).add (mult_rate p)
  rw [zero_add] at t
  apply t.congr'
  filter_upwards with l
  rw [rate2_mul (Nat.mul_pos (by decide) (pb l)) (positive p l),rate2_mul (by decide) (pb l)]

theorem short_room (pb : ∀ l, 1 ≤ b l)
    (lim : Tendsto (fun l => rate2 (2*l) (b l)) atTop (𝓝 α))
    (p : 0 < α) (t : α < τ) (l : α+τ < c) (u : c < 1) :
    ∀ᶠ i in atTop, 0 < short c i ∧ short c i ≤ i ∧
      2*(2*short c i+1)*(2*b i*mult τ i) ≤ 2^(2*short c i) ∧
      4*b i ≤ 2^short c i := by
  have cp : 0 < c := by linarith
  have tp := p.trans t
  have k := short_rate cp
  have h : Tendsto (fun i => rate2 (2*i) (2*i+1)) atTop (𝓝 0) := by
    have h := (log_error even_top).div_const (log 2)
    rw [zero_div] at h
    apply h.congr'
    filter_upwards with i
    rw [rate2,logb,Nat.cast_add,Nat.cast_one,div_right_comm]
  have y := ((rate2_const 2).add h).add (size_rate pb lim tp)
  rw [zero_add,zero_add] at y
  have z := k.const_mul 2
  rw [show 2*(c/2)=c by ring] at z
  have g := (rate2_const 4).add lim
  rw [zero_add] at g
  filter_upwards [y.eventually_lt z l,g.eventually_lt k (by linarith : α < c/2),
    k.eventually_const_lt (show 0 < c/2 by positivity),
    eventually_gt_atTop 0] with i vol cone pos pi
  have pk : 0 < short c i := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,Nat.cast_zero,zero_div] at pos
    exact pos.false
  have ki : short c i ≤ i := Nat.floor_le_of_le
    (mul_le_of_le_one_left (Nat.cast_nonneg _) u.le)
  have bi := pb i
  have mi := positive tp i
  refine ⟨pk,ki,?_,?_⟩
  · apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (show 2*short c i+1 ≤ 2*i+1 by omega)))
    apply le_of_lt
    apply rate2_large (n := 2*i) (by positivity)
    rw [rate2_mul (by positivity) (by positivity),rate2_mul (by decide) (by positivity),
      power_rate,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
    exact vol
  apply le_of_lt
  apply rate2_large (n := 2*i) (by positivity)
  rw [rate2_mul (by decide) bi,power_rate]
  exact cone

#print axioms mult_rate
#print axioms short_room
end
end OrdRanks.BoxesGap
