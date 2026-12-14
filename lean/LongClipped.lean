import LongCritical
import LongInterface

/-! Strict finite cuts from lower sums of the clipped Gaussian profile. -/
namespace LongChains.Critical
open Real Filter Finset intervalIntegral
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {t z : ℝ} {n : ℕ}

def clip (t x : ℝ) := min (A x) t

theorem clip_cont (t : ℝ) : Continuous (clip t) := A_cont.min continuous_const

/-- After the crossing, only the unmodified Gaussian tail is missing. -/
theorem area_clip (ht : 0 < t) (hz : level t ≤ z) :
    area (clip t) z = J t - T z := by
  have l : area (clip t) (level t) = t*level t := by
    by_cases h : t ≤ 1
    · have e : Set.EqOn (clip t) (fun _ => t) (Set.uIcc 0 (level t)) := by
        rw [Set.uIcc_of_le (level_nn _)]
        intro x hx
        exact min_eq_right ((level_eq ht h).symm.le.trans (A_mono hx.1 hx.2))
      rw [area,integral_congr e,integral_const,sub_zero,smul_eq_mul,mul_comm]
    · have e : level t = 0 := sqrt_eq_zero_of_nonpos (by
        have := log_nonneg (le_of_not_ge h)
        linarith)
      rw [e,area_zero,mul_zero]
  have u : Set.EqOn (clip t) A (Set.uIcc (level t) z) := by
    rw [Set.uIcc_of_le hz]
    intro x hx
    by_cases h : t ≤ 1
    · exact min_eq_left ((A_mono (level_nn t) hx.1).trans (level_eq ht h).le)
    · exact min_eq_left ((A_one x).trans (le_of_not_ge h))
  have e := area_add (clip_cont t) (level t) z
  rw [integral_congr u,←area_add A_cont,l] at e
  unfold J T
  linarith only [e]

def mesh (n : ℕ) := 1/(n:ℝ)
def trim (n : ℕ) := 1-mesh n
def binWidth (n : ℕ) := trim n * mesh n
def binHeight (n : ℕ) (i : Fin (n^2)) := trim n * A (((i.val:ℝ)+1)*mesh n)

theorem mesh_pos (hn : 2 ≤ n) : 0 < mesh n := by unfold mesh; positivity

theorem trim_range (hn : 2 ≤ n) : 0 < trim n ∧ trim n < 1 := by
  have p : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  unfold trim mesh
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr p),sub_lt_self _ (by positivity)⟩

theorem lower_sum (hn : 2 ≤ n) (ht : 0 < t) (hz : level t ≤ n) :
    (trim n)^2 * (J t - T n - mesh n) ≤
      ∑ i : Fin (n^2), binWidth n * min (binHeight n i) t := by
  have p := mesh_pos hn
  have b := trim_range hn
  have a : ((n^2:ℕ):ℝ)*mesh n = n := by
    unfold mesh
    push_cast
    field_simp; ring
  have s := (riemann (clip_cont t) (fun _ _ hx h => min_le_min (A_mono hx h) le_rfl)
    (fun _ => le_min (A_pos _).le ht.le) ((min_le_left _ _).trans (A_one _)) p.le (n^2)).1
  rw [a,area_clip ht hz,←Fin.sum_univ_eq_sum_range] at s
  apply le_trans (mul_le_mul_of_nonneg_left s (sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  let x := ((i.val:ℝ)+1)*mesh n
  have cmp : trim n * clip t x ≤ min (binHeight n i) t := by
    refine le_min (mul_le_mul_of_nonneg_left (min_le_left _ _) b.1.le) ?_
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) b.1.le).trans
      (mul_le_of_le_one_left ht.le b.2.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left cmp (mul_nonneg b.1.le p.le))
  change trim n ^ 2 * (mesh n * clip t x) ≤ trim n * mesh n * (trim n * clip t x)
  exact le_of_eq (by ring)

theorem cuts_eventually (ht : 0 < t) {d : ℝ} (h : d < J t) :
    ∀ᶠ n : ℕ in atTop, d < ∑ i : Fin (n^2), binWidth n * min (binHeight n i) t := by
  have m : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have a := ((m.const_sub 1).pow 2).mul
    (((tail_zero.comp tendsto_natCast_atTop_atTop).const_sub (J t)).sub m)
  rw [sub_zero,one_pow,one_mul,sub_zero,sub_zero] at a
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (level t)),
    a.eventually (lt_mem_nhds h)] with n hn hz small
  exact small.trans_le (lower_sum hn ht hz)

#print axioms area_clip
#print axioms cuts_eventually
end
end LongChains.Critical
