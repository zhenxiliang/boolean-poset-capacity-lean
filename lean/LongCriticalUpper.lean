import LongCritical
import LongMaximum

/-! The moving shifted cut, including the change of minimizing shift. -/
namespace LongChains.Critical
open Real Filter SymmetricChains
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000
variable {K : ℕ → ℕ} {c z : ℝ}

def scaleRows (N k : ℕ) := (maxRows (N+1) k:ℝ)/width N

theorem shifted_cut (hc : 0 < c) (kc : Tendsto (fun n => (K n:ℝ)/√(n:ℝ)) atTop (𝓝 c))
    (l : c ≤ z) (u : z < 2*c) {y : ℝ} (hy : T z/(2*c-z) < y) :
    ∀ᶠ N in atTop, scaleRows N (K N) < y := by
  let t := radius (z-c)
  let d := fun N => K N + t N - 1
  have tc : Tendsto (fun n => (t n:ℝ)/√(n:ℝ)) atTop (𝓝 (z-c)) :=
    radius_tends (sub_nonneg.mpr l)
  have less : ∀ᶠ N in atTop, t N < K N := by
    filter_upwards [tc.eventually_lt kc (by linarith),eventually_ge_atTop 1] with N h pos
    rw [div_lt_div_iff_of_pos_right (by positivity)] at h
    exact_mod_cast h
  have dc : Tendsto (fun n => (d n:ℝ)/√(n:ℝ)) atTop (𝓝 z) := by
    have h := (kc.add tc).sub (tendsto_const_nhds.div_atTop (a:=(1:ℝ)) sqrt_top)
    rw [show c+(z-c)-0=z by ring] at h
    apply h.congr'
    filter_upwards [less] with N lt
    unfold d
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,sub_div,add_div]
  have diff : Tendsto (fun n => ((K n - t n:ℕ):ℝ)/√(n:ℝ)) atTop (𝓝 (2*c-z)) := by
    have h := kc.sub tc
    rw [show c-(z-c)=2*c-z by ring] at h
    apply h.congr'
    filter_upwards [less] with N lt
    rw [Nat.cast_sub lt.le,sub_div]
  have pz := (hc.trans_le l).le
  have test := (tail_tends pz dc).div diff (sub_pos.mpr u).ne'
  filter_upwards [less,eventual_fit pz dc,eventually_ge_atTop 1,
    test.eventually_lt_const hy] with N lt fit hn b
  apply lt_of_le_of_lt _ b
  have cut := max_shift hn lt (show K N+t N-1 ≤ N+1 by unfold d at fit; omega)
  have e : (K N-t N) * maxRows (N+1) (K N) ≤ tails N (d N) :=
    Nat.le_sub_of_add_le cut
  have cmp : ((K N-t N:ℕ):ℝ) * maxRows (N+1) (K N) ≤ tails N (d N) := by exact_mod_cast e
  have p : 0 < ((K N-t N:ℕ):ℝ) := by exact_mod_cast (show 0 < K N-t N by omega)
  simp only [Pi.div_apply,scaleRows,tail]
  rw [le_div_iff₀ (by positivity),div_mul_div_comm,div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rwa [mul_comm]

theorem upper (hc : 0 < c) (kc : Tendsto (fun n => (K n:ℝ)/√(n:ℝ)) atTop (𝓝 c))
    {y : ℝ} (hy : F c < y) : ∀ᶠ N in atTop, scaleRows N (K N) < y :=
  shifted_cut hc kc (best_mem hc).1 (best_mem hc).2 hy

#print axioms upper
end
end LongChains.Critical
