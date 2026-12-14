import LongGaussian
import LongAttain

/-! The continuous allocation statement follows from the group cut
test, with the exact integral and the quantifiers over all groups. -/
namespace LongChains.Critical
open Real Filter Finset SymmetricChains BooleanExtensions MeasureTheory
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {G : Type} [Fintype G] {p D : G → ℝ} {l : ℕ → G → ℕ}

theorem allocation_cuts (pp : ∀ g, 0 < p g) (pd : ∀ g, 0 < D g) (u : G → ℝ → ℝ)
    (range : ∀ g, ∀ᵐ x, 0 ≤ u g x ∧ u g x ≤ 1) (value : ∀ g, ∫ x, u g x = D g)
    (cost : ∀ᵐ x, ∑ g, p g * u g x ≤ gaussian x) :
    CutTest p D := by
  have int (g : G) : Integrable (u g) := by
    by_contra bad
    have eq := value g
    rw [integral_undef bad] at eq
    exact (pd g).ne eq
  have prod (g : G) (_ : g ∈ (univ : Finset G)) :
      Integrable (fun x => p g * u g x) := (int g).const_mul _
  intro S hS
  have pos := sum_pos (s:=S) (fun g _ => pp g) hS
  obtain ⟨a,b⟩ := J_integral pos
  rw [b]
  have each (g) (_ : g ∈ S) := prod g (mem_univ _)
  have le : ∀ᵐ x, (∑ g ∈ S, p g * u g x) ≤ min (∑ g ∈ S, p g) (gaussian x) := by
    filter_upwards [(ae_all_iff (μ:=(MeasureTheory.volume : Measure ℝ))).mpr range,cost] with x hx load
    refine le_min (sum_le_sum fun g _ => mul_le_of_le_one_right (pp g).le (hx g).2) ?_
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun g _ _ => mul_nonneg (pp g).le (hx g).1)).trans load
  have e := integral_mono_ae (integrable_finset_sum S each) a le
  rw [integral_finset_sum S each] at e
  simpa only [integral_const_mul,value] using e

theorem allocation (discrete : DiscreteClaim) (pp : ∀ g, 0 < p g) (pd : ∀ g, 0 < D g)
    (lim : ∀ g, Tendsto (fun N => (l N g:ℝ)/√(N:ℝ)) atTop (𝓝 (D g)))
    (u : G → ℝ → ℝ)
    (range : ∀ g, ∀ᵐ x, 0 ≤ u g x ∧ u g x ≤ 1) (value : ∀ g, ∫ x, u g x = D g)
    (cost : ∀ᵐ x, ∑ g, p g * u g x ≤ gaussian x) (ε : ℝ) (pe : 0 < ε) :
    ∀ᶠ N in atTop, ∃ m : G → ℕ, (∀ g, (p g - ε) * width N ≤ m g) ∧
      Realized m (l N) N := by
  obtain ⟨m,conv,pack⟩ := sufficient discrete pp pd lim (allocation_cuts pp pd u range value cost)
  have size : ∀ᶠ N in atTop, ∀ g, (p g - ε) * width N ≤ m N g := by
    apply eventually_all.mpr
    intro g
    filter_upwards [(conv g).eventually (lt_mem_nhds (sub_lt_self _ pe))] with N h
    exact ((lt_div_iff₀ (width_pos _)).mp h).le
  filter_upwards [size,pack] with N bound ok
  exact ⟨m N,bound,ok⟩

theorem criterion_integral (discrete : DiscreteClaim) (pp : ∀ g, 0 < p g)
    (pd : ∀ g, 0 < D g)
    (lim : ∀ g, Tendsto (fun N => (l N g:ℝ)/√(N:ℝ)) atTop (𝓝 (D g))) :
    Attainable p l ↔ ∀ S : Finset G, S.Nonempty →
      ∑ g ∈ S, p g*D g ≤ ∫ x, min (∑ g ∈ S,p g) (exp (-2*x^2)) := by
  rw [group_criterion discrete pp pd lim,CutTest]
  apply forall_congr'
  intro S
  apply forall_congr'
  intro hS
  rw [(J_integral (sum_pos (s:=S) (fun g _ => pp g) hS)).2]
  rfl

#print axioms allocation
#print axioms criterion_integral
end
end LongChains.Critical
