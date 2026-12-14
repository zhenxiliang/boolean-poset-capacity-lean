import LongMix
import LongEmbedding
import TenOpt

/-!
# Optimal prefix and exact capacity of the long-chain examples
GPT、甄喜亮、胡涵
-/
namespace LongChains
open Finset Blocks BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
variable {a k M D : ℕ} {base : Bool}

theorem level_cost (a k M D : ℕ) :
    (2:ℝ)^(a+2) * level k M D = (2:ℝ)^a * (2*k*M + 4 + D) := by
  rw [pow_add,level]
  ring

theorem exact_cost (a k M D : ℕ) (base : Bool) :
    (2:ℝ)^a * (2*k*M + 4 + D) ∈ costs (index a k M D base) := by
  exact ⟨a+2,by rw [skeleton_size]; omega,_,_,_,mix_feasible a k M D base,
    (level_cost a k M D).symm⟩

theorem lower_bound {c : ℝ} (hc : c ∈ costs (index a k M D true)) :
    (2:ℝ)^a * (2*k*M + 4 + D) ≤ c := by
  obtain ⟨r,_,g,w,L,hf,rfl⟩ := hc
  let S : Finset (P a k M D) := {.u,.v,.p,.q}
  have outer (x : outside a k M D true) : .u ≤ x.val := by
    rcases external x with ⟨i,j,rfl⟩|⟨d,rfl⟩
    · exact .inl rfl
    · exact rfl
  have points (z : P a k M D) (hz : z ∈ S) :
      z ∉ outside a k M D true ∧ .u ≤ z := by
    change z ∉ outside a k M D true ∧ precedes .u z
    cases z <;> simp [S,precedes] at *
  have b := hf.cone_lower (u:=.u) (by simp) (stem_bits hf.key) outer S points
  have count : S.card = 4 := by simp [S]
  rw [count,card_A] at b
  push_cast at b
  apply le_trans _ b
  exact le_of_eq (by ring)

/-- Formula (7) with D arbitrary additional outside singletons. -/
theorem lambda_exact (a k M D : ℕ) :
    Lambda (index a k M D true) = (2:ℝ)^a * (2*k*M + 4 + D) :=
  le_antisymm (Lambda_le _ (exact_cost a k M D true)) (lower_bound (attained _))

theorem star_exact (a k M D : ℕ) :
    rStar (index a k M D true) = a+2 := by
  apply rStar_eq
  · exact ⟨by rw [skeleton_size]; omega,_,_,_,mix_feasible a k M D true,
      (lambda_exact a k M D).trans (level_cost a k M D).symm⟩
  · rintro r ⟨_,g,w,L,hf,_⟩
    exact length_lower hf.key

/-- The two skeleton chains are independent in the original example. -/
theorem original_lambda (k M : ℕ) :
    Lambda (index 0 k M 0 false) = 2*(k:ℝ)*M + 4 := by
  refine le_antisymm ?_ ?_
  · simpa using Lambda_le _ (exact_cost 0 k M 0 false)
  · have b := (sandwich (index 0 k M 0 false)).1
    rw [card_V] at b
    push_cast at b
    exact le_trans (le_of_eq (by ring)) b

theorem original_star (k M : ℕ) :
    rStar (index 0 k M 0 false) = 2 := by
  apply rStar_eq
  · refine ⟨by rw [skeleton_size]; decide,_,_,_,mix_feasible 0 k M 0 false,?_⟩
    rw [original_lambda,level]
    ring
  · rintro r ⟨_,g,w,L,hf,_⟩
    let S := skeleton (outside 0 k M 0 false)
    have inj : Set.InjOn g S := fun _ hx _ hy e =>
      hf.key.1 ((mem_sk _ _).mp hx) ((mem_sk _ _).mp hy) e
    have b := card_le_univ (S.image g)
    rw [card_image_of_injOn inj,Fintype.card_finset,Fintype.card_fin] at b
    unfold S at b
    rw [skeleton_size] at b
    by_contra! small
    have c := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 1 by omega)
    omega

#print axioms lambda_exact
#print axioms star_exact
#print axioms original_lambda
#print axioms original_star
end
end LongChains
