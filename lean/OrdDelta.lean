import OrdPotential

/-!
# Uniform control of fixed differences on a short moving interval
-/
namespace OrdRanks.Average
open Finset Real Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

def atIndex (x : ℝ) (n : ℕ) := ⌊(n:ℝ)*x⌋₊
def slopeAt (x : ℝ) := log ((1-x)/x) / log 2
def delta (n j : ℕ) := log (((n:ℝ)-j)/(j+1)) / log 2

theorem sqrt_big : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.mpr (fun k => eventually_atTop.mpr ⟨k*k,fun _ h => Nat.le_sqrt.mpr h⟩)

theorem sqrt_small : Tendsto (fun n : ℕ => (n.sqrt : ℝ)/n) atTop (𝓝 0) := by
  have u := (tendsto_natCast_atTop_atTop.comp sqrt_big).const_div_atTop (1 : ℝ)
  refine tendsto_const_nhds.squeeze' u (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have b : 0 < n.sqrt := Nat.pos_of_ne_zero (by rw [Ne,Nat.sqrt_eq_zero]; omega)
  change _ ≤ 1/(n.sqrt:ℝ)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Nat.sqrt_le n

theorem index_ratio {x : ℝ} (p : 0 < x) :
    Tendsto (fun n => (atIndex x n : ℝ)/n) atTop (𝓝 x) := by
  have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1).const_sub x
  rw [sub_zero] at h
  refine h.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity),mul_comm]
    exact (Nat.lt_floor_add_one _).le
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact Nat.floor_le (by positivity)

theorem end_ratio {x : ℝ} (p : 0 < x) (r : ℕ) :
    Tendsto (fun n => ((atIndex x n + n.sqrt + r : ℕ) : ℝ)/n) atTop (𝓝 x) := by
  have h := ((index_ratio p).add sqrt_small).add
    (tendsto_natCast_atTop_atTop.const_div_atTop (r : ℝ))
  simpa only [add_zero,Nat.cast_add,add_div] using h

theorem diff_formula {n j : ℕ} (p : j < n) :
    phaseLog n (j+1) - phaseLog n j = delta n j := by
  have hm : (n.choose (j+1) : ℝ) * (j+1) = (n.choose j : ℝ) * ((n:ℝ)-j) := by
    have h := congrArg (fun a : ℕ => (a : ℝ)) (Nat.choose_succ_right_eq n j)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub p.le] at h
    exact h
  have l := Nat.choose_pos p
  have u := Nat.choose_pos p.le
  have g : (0 : ℝ) < (n:ℝ)-j := sub_pos.mpr (by exact_mod_cast p)
  have t := congrArg log hm
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) g.ne'] at t
  rw [phaseLog,phaseLog,delta,← sub_div,log_div g.ne' (by positivity)]
  congr 1
  linarith

theorem delta_mono {i j n : ℕ} (l : i ≤ j) (u : j < n) : delta n j ≤ delta n i := by
  have a : (i:ℝ) ≤ j := by exact_mod_cast l
  have b : (j:ℝ) < n := by exact_mod_cast u
  unfold delta
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ)<2)).le
  exact log_le_log (div_pos (sub_pos.mpr b) (by positivity))
    (div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith))

theorem delta_limit {j : ℕ → ℕ} {x : ℝ} (p : 0 < x) (u : x < 1)
    (h : Tendsto (fun n => (j n : ℝ)/n) atTop (𝓝 x)) :
    Tendsto (fun n => delta n (j n)) atTop (𝓝 (slopeAt x)) := by
  have a := h.add (tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ))
  rw [add_zero] at a
  have z := (((h.const_sub 1).div a p.ne').log
    (div_pos (sub_pos.mpr u) p).ne').div_const (log 2)
  apply z.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  unfold delta
  congr 2
  field_simp

theorem diff_bound {n b B i r : ℕ} (l : i < B) (u : b+B+r < n) :
    r * delta n (b+B+r) ≤ phaseLog n (b+(r+i)) - phaseLog n (b+i) ∧
    phaseLog n (b+(r+i)) - phaseLog n (b+i) ≤ r * delta n b := by
  have eq : phaseLog n (b+(r+i)) - phaseLog n (b+i) =
      ∑ j ∈ range r, delta n (b+i+j) := by
    have telescope := sum_range_sub (fun j => phaseLog n (b+i+j)) r
    simp only [Nat.add_zero] at telescope
    rw [show b+(r+i) = b+i+r by omega,← telescope]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [←Nat.add_assoc,diff_formula (by omega : b+i+j < n)]
  rw [eq]
  constructor
  · have z := sum_le_sum (s := range r) (fun j hj => delta_mono
      (show b+i+j ≤ b+B+r by have := mem_range.mp hj; omega) u)
    simpa using z
  have z := sum_le_sum (s := range r) (fun j hj =>
    delta_mono (show b ≤ b+i+j by omega) (by have := mem_range.mp hj; omega : b+i+j < n))
  simpa using z

theorem uniform_diff {x : ℝ} (p : 0 < x) (u : x < 1) (r : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i < n.sqrt,
      |phaseLog n (atIndex x n+(r+i)) - phaseLog n (atIndex x n+i) - r*slopeAt x| ≤ ε := by
  have z := end_ratio p r
  have a := (delta_limit p u z).const_mul (r : ℝ)
  have b := (delta_limit p u (index_ratio p)).const_mul (r : ℝ)
  filter_upwards [z.eventually_lt_const u,eventually_gt_atTop (0 : ℕ),
    a.eventually_const_le (show (r:ℝ)*slopeAt x-ε < r*slopeAt x by linarith),
    b.eventually_le_const (show (r:ℝ)*slopeAt x < r*slopeAt x+ε by linarith)] with n t hn l v
  rw [div_lt_iff₀ (by positivity),one_mul] at t
  have endlt : atIndex x n+n.sqrt+r < n := by exact_mod_cast t
  intro i hi
  obtain ⟨g,k⟩ := diff_bound hi endlt
  rw [abs_le]
  constructor <;> linarith

#print axioms uniform_diff
end
end OrdRanks.Average
