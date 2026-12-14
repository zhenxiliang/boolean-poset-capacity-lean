import TenDiscrete
import LongAllocation
import LongCriticalBudget
import LongDecimal
import LongTailIntegral
import LongLower
import LongWorst
import LongIdentity

/-!
# Complete critical-window conclusions
GPT、甄喜亮、胡涵

All results below use the finite-rank theorem proved by Slots.discrete.
They concern actual subsets of finite cubes and actual minimum capacities.
The suffix dimension is N and the ambient dimension is N+1.
-/
namespace LongChains.Critical
open Real Filter Finset SymmetricChains BooleanExtensions MeasureTheory Blocks
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 950000

section Groups
variable {G : Type} [Fintype G] {p D : G → ℝ} {l : ℕ → G → ℕ}

/-- The group criterion (C), with the Lebesgue integral on the real line. -/
theorem criterion (pp : ∀ g, 0 < p g) (pd : ∀ g, 0 < D g)
    (lim : ∀ g, Tendsto (fun N => (l N g:ℝ)/√(N:ℝ)) atTop (𝓝 (D g))) :
    Attainable p l ↔ ∀ S : Finset G, S.Nonempty →
      ∑ g ∈ S, p g*D g ≤ ∫ x, min (∑ g ∈ S,p g) (exp (-2*x^2)) :=
  criterion_integral Slots.discrete pp pd lim

/-- Continuous allocation (2). All hypotheses on the functions may hold
almost everywhere. Positive prescribed integrals already imply integrability. -/
theorem continuous_allocation (pp : ∀ g, 0 < p g) (pd : ∀ g, 0 < D g)
    (lim : ∀ g, Tendsto (fun N => (l N g:ℝ)/√(N:ℝ)) atTop (𝓝 (D g)))
    (u : G → ℝ → ℝ)
    (range : ∀ g, ∀ᵐ x, 0 ≤ u g x ∧ u g x ≤ 1) (value : ∀ g, ∫ x, u g x = D g)
    (cost : ∀ᵐ x, ∑ g, p g * u g x ≤ exp (-2*x^2)) (ε : ℝ) (pe : 0 < ε) :
    ∀ᶠ N in atTop, ∃ m : G → ℕ, (∀ g, (p g - ε) * width N ≤ m g) ∧
      ∃ f : (Σ g, Fin (m g) × Fin (l N g)) → Cube N, Function.Injective f ∧
        ∀ g i, StrictMono fun j => f ⟨g,i,j⟩ :=
  allocation Slots.discrete pp pd lim u range value cost ε pe

end Groups

section Window
variable {K C : ℕ → ℕ} {c : ℝ}

/-- Formula (1), for the unrestricted maximum and the standard labels. -/
theorem critical_window (pc : 0 < c)
    (kc : Tendsto (fun n => (K n:ℝ)/√(n:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n => (maxRows (n+1) (K n):ℝ)/width n) atTop (𝓝 (F c)) ∧
    Tendsto (fun n => (standardMax n (K n):ℝ)/width n) atTop (𝓝 (F c)) ∧
    IsLeast ((fun z => T z / (2*c-z)) '' Set.Ico c (2*c)) (F c) ∧
    (c ≤ critical → F c = T c / c) ∧
    (critical < c → ∃ z, c < z ∧ z < 2*c ∧ z + R z = 2*c ∧ F c = A z) := by
  obtain ⟨std,actual⟩ := row_limits Slots.discrete pc kc
  exact ⟨actual,std,F_least pc,F_small,fun h =>
    ⟨best c,(at_large h).1,(at_large h).2.1,(at_large h).2.2,F_large h⟩⟩

theorem critical_capacity (pc : 0 < c) (kc : Window K c) :
    Tendsto (fun n => 1 - Lambda (index 0 (K n) (maxRows (n+1) (K n)) 0 false)/(2:ℝ)^(n+1))
      atTop (𝓝 (1-√(2/π)*c*F c)) :=
  critical_loss Slots.discrete pc kc

/-- The first forbidden instance, with the highest LP cost among all
skeletons of the given sublinear size. -/
theorem critical_skeleton (pc : 0 < c) (kc : Window K c) (budget : SublinearBudget K C) :
    (∀ᶠ n in atTop, ¬Admits (Original (K n) (forbidden n (K n))) (n+1)) ∧
    Tendsto (fun n => 1 - strongest (K n) (forbidden n (K n)) (C n) / 2^(n+1)) atTop
      (𝓝 (1-√(2/π)*c*F c)) :=
  ⟨(eventually_pos pc kc).mono fun _ h => exceeds _ h,
    strongest_critical Slots.discrete pc kc budget⟩

end Window

#print axioms criterion
#print axioms continuous_allocation
#print axioms critical_window
#print axioms critical_capacity
#print axioms critical_skeleton
end
end LongChains.Critical
