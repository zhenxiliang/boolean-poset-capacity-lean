import LongInvariant
import LongBudget

/-!
# Maximizing capacity over all skeletons of a sublinear size
GPT、甄喜亮、胡涵

The prefix feasibility bound is uniform over partitions. The canonical
one-row encoding can therefore be used to take an actual maximum in a
finite set. No cleanliness assumption is imposed on competing skeletons.
-/
namespace LongChains
open Finset BooleanExtensions Blocks Real Filter
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 900000
variable {k N M B : ℕ}

def skeletonValues (k M B : ℕ) : Set ℝ :=
  {x | ∃ (A : Set (Original k M)) (I : Type) (_ : Fintype I) (idx : A → I),
    (skeleton A).card ≤ B ∧ (∀ x y : A, x ≤ y → idx x = idx y) ∧ x = Lambda idx}

def strongest (k M B : ℕ) := sSup (skeletonValues k M B)

theorem strongest_spec (k M B : ℕ) : IsGreatest (skeletonValues k M B) (strongest k M B) := by
  let T := univ.filter fun A : Set (Original k M) => (skeleton A).card ≤ B
  have ne : T.Nonempty := by
    refine ⟨Set.univ,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simp [skeleton]
  let f := fun A : Set (Original k M) => Lambda (fun _ : A => ())
  obtain ⟨A,hA,best⟩ := exists_max_image T f ne
  have max : IsGreatest (skeletonValues k M B) (f A) := by
    refine ⟨⟨A,Unit,inferInstance,_,(mem_filter.mp hA).2,fun _ _ _ => rfl,rfl⟩,?_⟩
    rintro _ ⟨S,I,inst,idx,hs,same,rfl⟩
    have eq : Lambda idx = f S := Lambda_invariant same (fun _ _ _ => rfl)
    exact eq.le.trans (best S (mem_filter.mpr ⟨mem_univ _,hs⟩))
  unfold strongest
  rw [max.csSup_eq]
  exact max

theorem strongest_bounds {n t : ℕ} (hk : 2 ≤ k) (dim : N = n+t) (near : N ≤ 2*n)
    (small : k^2 ≤ n) (limit : B ≤ standardMax n k) (room : standardMax n k ≤ M) :
    scaledSlack N k M - 34/2^t ≤ weighted N k (strongest k M B) ∧
    weighted N k (strongest k M B) ≤ scaledSlack N k M := by
  obtain ⟨A,I,inst,idx,hs,_,eq⟩ := (strongest_spec k M B).1
  rw [eq]
  exact weighted_bounds idx hk dim near small (hs.trans limit) room

variable {K C : ℕ → ℕ}

def SublinearBudget (K C : ℕ → ℕ) :=
  Tendsto (fun N => (C N:ℝ) / forbidden N (K N)) atTop (𝓝 0)

theorem fixed_shift (slow : Slow K) (budget : SublinearBudget K C) (t : ℕ) :
    ∀ᶠ N in atTop,
      let k := K N
      let M := forbidden N k
      scaledSlack N k M - 34/2^t ≤ weighted N k (strongest k M (C N)) ∧
      weighted N k (strongest k M (C N)) ≤ scaledSlack N k M := by
  have b := (show Tendsto _ _ _ from budget).eventually_lt_const
    (show (0:ℝ) < 1/2^(t+3) by positivity)
  filter_upwards [b,slow.1,slow.2.eventually_lt_const (show (0:ℝ)<1/136 by norm_num),
    eventually_ge_atTop (2*t+1)] with N size hk tiny high
  let n := N-t
  have pn : 0 < n := by unfold n; omega
  have near : N ≤ 2*n := by unfold n; omega
  have dim : N = n+t := by unfold n; omega
  have small : (K N:ℝ)/√(n:ℝ) ≤ 1/68 := by
    have rt : √(N:ℝ) ≤ 2*√(n:ℝ) := by
      rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity)]
      exact_mod_cast (show N ≤ 2^2*n by omega)
    rw [div_le_iff₀ (by positivity)]
    have hN : 0 < N := by omega
    rw [div_lt_iff₀ (by positivity)] at tiny
    linarith
  have sq : (K N)^2 ≤ n := by
    rw [div_le_iff₀ (by positivity)] at small
    have p : (K N:ℝ) ≤ √(n:ℝ) := by linarith only [small,sqrt_nonneg (n:ℝ)]
    exact_mod_cast (le_sqrt (by positivity) (by positivity)).mp p
  have scale := prefix_room pn hk dim small
  have pos : 0 < forbidden N (K N) := Nat.succ_pos _
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at size
  have cmp : C N * 2^(t+3) < forbidden N (K N) := by exact_mod_cast size
  have limit : C N ≤ standardMax n (K N) := by
    rw [mul_comm] at cmp
    exact Nat.le_of_mul_le_mul_left (cmp.le.trans scale) (by positivity)
  exact strongest_bounds hk dim near sq limit (shorter_max pn (by omega) (by omega))

/-- Formula (10) in the obstruction appendix. The normalization uses
    n = N+1, the ambient dimension including the distinguishing bit. -/
theorem strongest_limit (slow : Slow K) (budget : SublinearBudget K C) :
    Tendsto (fun N => weighted N (K N)
      (strongest (K N) (forbidden N (K N)) (C N))) atTop (𝓝 (√(2/π))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have decay := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
    (eventually_gt_atTop (68/ε))
  obtain ⟨t,ht⟩ := decay.exists
  have e : 34/(2:ℝ)^t < ε/2 := by
    rw [div_lt_iff₀ (by positivity)]
    change 68/ε < (2:ℝ)^t at ht
    rw [div_lt_iff₀ he] at ht
    nlinarith only [ht]
  have conv := Metric.tendsto_nhds.mp (forbidden_asymptotic slow) (ε/2) (by positivity)
  filter_upwards [fixed_shift slow budget t,conv] with N bounds close
  rw [Real.dist_eq,abs_lt] at close ⊢
  unfold forbidden at *
  constructor <;> linarith only [bounds.1,bounds.2,close.1,close.2,e,he]

#print axioms strongest_spec
#print axioms strongest_limit
end
end LongChains
