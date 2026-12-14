import OrdCliqueProof

/-!
# Promise and size bounds for the rank decision problem
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section

namespace Clique.Instance.Point
variable (G : Instance)

theorem plus_one : Feasible (Point G) (G.m+1) := by
  let f : Point G → Fin (G.m+1) := assign ∅ ∅
  have h : StrictMono f := assign_mono.mpr (by intro e he; simp at he)
  refine ⟨fun x => (f x).castSucc,fun _ _ l => Fin.castSucc_lt_castSucc_iff.mpr (h l),?_⟩
  intro j
  cases j using Fin.lastCases with
  | last =>
    simp [count,Fin.castSucc_ne_last]
  | cast i =>
    have e : count (fun x => (f x).castSucc) i.castSucc = count f i := by
      unfold count
      congr 1
      exact filter_congr (fun x _ => ⟨fun e => Fin.castSucc_injective _ e,fun e => congrArg Fin.castSucc e⟩)
    rw [e]
    unfold f
    rw [assigned_count]
    simp only [card_empty,ite_self,add_zero,Nat.sub_zero]
    have low : G.fixed i ≤ bin G.m i := Nat.sub_le _ _
    by_cases b : i = G.B
    · subst i
      rw [if_pos rfl,if_neg G.BC.ne]
      have eq : bin (G.m+1) G.B.castSucc = bin G.m G.A + bin G.m G.B :=
        Nat.choose_succ_succ' G.m (G.p+1)
      have := G.largeA
      omega
    by_cases c : i = G.C
    · subst i
      rw [if_neg b,if_pos rfl]
      have eq : bin (G.m+1) G.C.castSucc = bin G.m G.B + bin G.m G.C :=
        Nat.choose_succ_succ' G.m (G.p+2)
      have := G.largeB
      omega
    rw [if_neg b,if_neg c]
    exact low.trans (Nat.choose_le_succ _ _)

/-- The reduction uses v+w indexed flexible points. All other points are
fixed, including one full chain, and the image has polynomial size. -/
theorem reduction :
    Fintype.card (Point G) = 2^G.m ∧
    Fintype.card (Point G) ≤ 64 * (G.v+G.w+2)^2 ∧
    Height (Point G) (G.m+1) ∧
    (rho (Point G) = G.m ∨ rho (Point G) = G.m+1) ∧
    (rho (Point G) = G.m ↔ G.Yes) ∧ (rho (Point G) = G.m+1 ↔ ¬G.Yes) := by
  have l := chain_rho (height G).1
  have u := rho_le (plus_one G)
  have eq : rho (Point G) ≤ G.m ↔ G.Yes := rho_iff.trans (correct G)
  refine ⟨size G,polynomial G,height G,by omega,?_,?_⟩
  · rw [← eq]; omega
  rw [← eq]; omega

#print axioms reduction
end Clique.Instance.Point

variable {P : Type} [PartialOrder P] [Fintype P] {m r : ℕ}

/-- A direct certificate using two nested scans. For m below the trivial
cutoff there are at most |P|² pairs and at most |P|² rank/point tests. -/
theorem rank_certificate (P : Type) [PartialOrder P] [Fintype P] (m : ℕ) :
    rho P ≤ m ↔ Fintype.card P - 1 ≤ m ∨
      (m+1 ≤ Fintype.card P ∧ ∃ t : P → Fin (m+1),
        (∀ x y, x < y → t x < t y) ∧ ∀ i, count t i ≤ m.choose i) := by
  constructor
  · intro h
    by_cases z : Fintype.card P - 1 ≤ m
    · exact .inl z
    obtain ⟨t,u,f⟩ := rho_iff.mp h
    exact .inr ⟨by omega,t,fun _ _ h => u h,f⟩
  rintro (h|⟨_,t,u,f⟩)
  · exact ((rho_le_dim P).trans (dim_lt_size P)).trans h
  exact rho_le ⟨t,fun x y => u x y,f⟩

theorem certificate_tests (P : Type) [Fintype P] (m : ℕ) (s : m < Fintype.card P - 1) :
    Fintype.card (P × P) + Fintype.card (Fin (m+1) × P) ≤ 2 * Fintype.card P ^ 2 := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,sq,two_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

#print axioms rank_certificate
end
end OrdRanks
