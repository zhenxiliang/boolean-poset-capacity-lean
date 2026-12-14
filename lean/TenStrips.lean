import TenGale
import LongInterface

/-! From strict real cut inequalities to a fixed finite set of route
colours.  There is no continuous max-flow assumption.  Each actual rank
is itself a column of the zero-one matrix. -/
open Finset Real Filter LongChains.Critical SymmetricChains
open scoped Classical Topology
noncomputable section
namespace Slots
set_option maxHeartbeats 1500000
variable {G : Type} [Fintype G] {L : ℕ} {p D : G → ℝ} {len : ℕ → G → ℕ}
    {b : Fin L → ℝ} {w : ℝ}

def tokens (n : ℕ) (x : ℝ) := ⌊x*n⌋₊ + 1

theorem floor_ratio (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => (⌊x*n⌋₊:ℝ) / n) atTop (𝓝 x) := by
  have l := (tendsto_const_nhds (x:=x)).sub
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  rw [sub_zero] at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with i hi
    have c : (0:ℝ) < i := Nat.cast_pos.mpr hi
    rw [le_div_iff₀ c,sub_mul,div_mul_cancel₀ _ c.ne']
    linarith [Nat.lt_floor_add_one (x*i)]
  filter_upwards [eventually_gt_atTop 0] with i hi
  rw [div_le_iff₀ (Nat.cast_pos.mpr hi)]
  exact Nat.floor_le (by positivity)

theorem token_ratio (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n => (tokens n x:ℝ)/n) atTop (𝓝 x) := by
  simpa only [add_zero,tokens,Nat.cast_add,Nat.cast_one,add_div] using
    (floor_ratio x hx).add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ)))

def Strict (c : G → ℕ) (D : G → ℝ) (B : Fin L → ℕ) (w : ℝ) :=
  ∀ S : Finset G, S.Nonempty →
    ∑ g ∈ S, (c g:ℝ)*D g < ∑ i, w*(min (B i) (∑ g ∈ S, c g):ℕ)

theorem discretize (lp : ∀ g, 0 < p g) (bp : ∀ i, 0 < b i)
    (cuts : ∀ S : Finset G, S.Nonempty →
        ∑ g ∈ S, p g * D g < ∑ i, w * min (b i) (∑ g ∈ S, p g)) :
    ∃ (q : ℕ) (c : G → ℕ) (B : Fin L → ℕ), 0 < q ∧
      (∀ g, p g*q < c g) ∧ (∀ i, (B i:ℝ) ≤ b i*q) ∧ Strict c D B w := by
  let c (q) g := tokens q (p g)
  let B (q : ℕ) i := ⌊b i*q⌋₊
  have lim : ∀ᶠ q in atTop, Strict (c q) D (B q) w := by
    unfold Strict
    rw [Filter.eventually_all]
    intro S
    by_cases ne : S.Nonempty
    · have a := tendsto_finset_sum S
        (fun g _ => (token_ratio (p g) (lp g)).mul_const (D g))
      have t := tendsto_finset_sum S (fun g _ => token_ratio (p g) (lp g))
      have z := tendsto_finset_sum univ (fun i _ =>
        ((floor_ratio (b i) (bp i)).min t).const_mul w)
      filter_upwards [a.eventually_lt z (cuts S ne),eventually_gt_atTop 0] with q h hq
      intro _
      apply (div_lt_div_iff_of_pos_right (show 0 < (q:ℝ) by positivity)).mp
      have u (i) :
          w * (min (B q i) (∑ g ∈ S, c q g):ℕ) / q =
          w * min ((B q i:ℝ)/q) (∑ g ∈ S, (c q g:ℝ)/q) := by
        rw [Nat.cast_min,Nat.cast_sum,mul_div_assoc,← min_div_div_right (by positivity),sum_div]
      rw [sum_div,sum_div]
      simp only [u,div_mul_eq_mul_div] at h ⊢
      exact h
    · exact Eventually.of_forall fun _ hn => (ne hn).elim
  obtain ⟨q,u,hq⟩ := (lim.and (eventually_gt_atTop 0)).exists
  exact ⟨q,c q,B q,hq,fun g => by simpa [c,tokens] using Nat.lt_floor_add_one (p g*q),
    fun i => Nat.floor_le (mul_nonneg (bp i).le (by positivity)),u⟩

theorem full_cuts (c : G → ℕ) (B : Fin L → ℕ)
    (ht : ∀ g, Tendsto (fun N => (len N g:ℝ)/√(N:ℝ)) atTop (𝓝 (D g)))
    (bound : Strict c D B w) :
    ∀ᶠ N : ℕ in atTop, ∀ R : Fin L → Finset ℕ, (∀ i, w*√(N:ℝ) ≤ (R i).card) →
      ∀ S : Finset G, S.Nonempty → ∑ g ∈ S, c g * len N g ≤
        ∑ j : (Σ i, ↥(R i)), min (B j.fst) (∑ g ∈ S, c g) := by
  have semi : ∀ᶠ N : ℕ in atTop, ∀ S : Finset G, S.Nonempty →
      (∑ g ∈ S, (c g:ℝ)*len N g) / √(N:ℝ) ≤ ∑ i, w*(min (B i) (∑ g ∈ S,c g):ℕ) := by
    rw [Filter.eventually_all]
    intro S
    by_cases ne : S.Nonempty
    · have t := tendsto_finset_sum S (fun g _ => (ht g).const_mul (c g:ℝ))
      filter_upwards [t.eventually_lt_const (bound S ne)] with N e _
      rw [sum_div,show (fun g => (c g:ℝ)*len N g / √(N:ℝ)) =
          (fun g => (c g:ℝ)*(len N g / √(N:ℝ))) from funext fun _ => mul_div_assoc _ _ _]
      exact e.le
    · exact Eventually.of_forall fun _ hn => (ne hn).elim
  filter_upwards [semi,eventually_gt_atTop 0] with N e pos
  intro R big S hn
  rw [Fintype.sum_sigma]
  have l := (div_le_iff₀ (by positivity : 0 < √(N:ℝ))).mp (e S hn)
  rw [sum_mul] at l
  have z : ∑ g ∈ S, (c g:ℝ)*len N g ≤
      ∑ i, ((R i).card:ℝ)*(min (B i) (∑ g ∈ S, c g):ℕ) := by
    refine l.trans (sum_le_sum fun i _ => ?_)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (big i) (by positivity)
  simp only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul]
  exact_mod_cast z

end Slots
