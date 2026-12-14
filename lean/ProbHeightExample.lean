import ProbHeightLimit

/-! Complete parameter and existence statement for the wide-layer examples. -/
namespace WideLayers
open Finset BooleanExtensions Blocks Real Filter
open scoped Classical Topology
noncomputable section
variable {N M t w : ℕ}

theorem height (ht : 2 ≤ t) (hw : 2 ≤ w) (hm : 0 < M) :
    OrdRanks.Height (extSet t w M) (2*t) := by
  let i : Fin M := ⟨0,hm⟩
  let a : Fin w := ⟨0,by omega⟩
  let f := fun j : Fin (2*t) => (⟨point i j a,trivial⟩ : extSet t w M)
  exact ⟨⟨f,fun j k e => point_lt i j k e a a⟩,rows_height ht hw _⟩

theorem example_at (ht : 2 ≤ t) (hw : 2 ≤ w) (size : gap t w ≤ N-1) :
    Decomposition (index t w (copies N t w)) (2*t*w) ∧
    OrdRanks.Height (extSet t w (copies N t w)) (2*t) ∧
    (skeleton (extSet t w (copies N t w))).card = 4 ∧
    Lambda (index t w (copies N t w)) = 2*(t:ℝ)*w*copies N t w+4 ∧
    ¬Admits (Wide t w (copies N t w)) (N+1) :=
  ⟨decomposition ht hw _,height ht hw (Nat.succ_pos _),
    LongChains.skeleton_size 0 (t*w) _ 0 false,lambda _ _ _,impossible ht hw size⟩

theorem appendix_three (T W : ℕ → ℕ)
    (ht : ∀ᶠ N in atTop, 2 ≤ T N) (hw : ∀ᶠ N in atTop, 2 ≤ W N)
    (slow : Tendsto (fun N => (gap (T N) (W N):ℝ)/√(N:ℝ)) atTop (𝓝 0)) :
    (∀ᶠ N : ℕ in atTop, ¬Admits
      (Wide (T N) (W N) (copies N (T N) (W N))) (N+1)) ∧
    Tendsto (fun N => normalized N (T N) (W N)) atTop (𝓝 (√(2/π))) ∧
    ∀ᶠ N : ℕ in atTop, (√(2/π)/8)*(2*(T N:ℝ)) *
      logb 2 (2*(T N:ℝ)*W N / (2*T N)) / √((N:ℝ)+1) ≤ slack N (T N) (W N) := by
  have l := asymptotic T W ht hw slow
  refine ⟨?_,l,?_⟩
  · filter_upwards [ht,hw,slow.eventually_lt_const (by norm_num : (0:ℝ)<1),
      eventually_ge_atTop 1] with N t w a b
    have sm : (gap (T N) (W N):ℝ) < √(N:ℝ) := by
      simpa using (div_lt_iff₀ (by positivity : (0:ℝ) < √(N:ℝ))).mp a
    have sq : (gap (T N) (W N))^2 < N := by
      have p := pow_lt_pow_left₀ sm (by positivity) (by decide : (2:ℕ) ≠ 0)
      rw [sq_sqrt (by positivity)] at p
      exact_mod_cast p
    exact impossible t w (Nat.le_sub_one_of_lt (by nlinarith))
  · have pos : (0:ℝ) < √(2/π) := by positivity
    filter_upwards [ht,hw,l.eventually (lt_mem_nhds (half_lt_self pos))] with N t w c
    have e := gap_pos t w
    change _ < normalized N (T N) (W N) at c
    rw [normalized,lt_div_iff₀ (by positivity)] at c
    rw [div_le_iff₀ (by positivity)]
    linarith only [c,mul_le_mul_of_nonneg_left (log_lower t w) pos.le]

#print axioms example_at
#print axioms appendix_three
end
end WideLayers
