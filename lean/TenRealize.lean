import TenDrift

open TestRounding Finset BooleanExtensions SymmetricChains Slots
open scoped Classical
noncomputable section
namespace Moment
set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] {N q : ℕ} {l : I → ℕ}

def jumpCost (F : Tracks I l N q) (i : I) (j : Fin (l i)) (z : Cube N → Option I) :=
  if e : j.val+1 < l i then stepError i q (F.row i j) (F.row i ⟨j.val+1,e⟩) z else 0

def initialCost (F : Tracks I l N q) (i : I) (z : Cube N → Option I) :=
  if e : 0 < l i then |((painted z i (F.row i ⟨0,e⟩)).card:ℝ) - (width N:ℝ)/q| else 0

def cost (F : Tracks I l N q) (i : I) (z : Cube N → Option I) :=
  initialCost F i z + ∑ j, jumpCost F i j z

def error (q N k : ℕ) : ℝ :=
  2*(q:ℝ)/N + k*(2*price q/N)

theorem jump_nn (F : Tracks I l N q) (i) (j) (z) : 0 ≤ jumpCost F i j z := by
  unfold jumpCost
  split
  · exact stepError_nn _ _ _ _ _
  · exact le_rfl

theorem cost_nn (F : Tracks I l N q) (i) (z) : 0 ≤ cost F i z := by
  unfold cost
  apply add_nonneg _ (sum_nonneg fun _ _ => jump_nn _ _ _ _)
  unfold initialCost
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem mean_cost (F : Tracks I l N q) (hm : 32 ≤ N) (hq : 0 < q) (i : I) :
    (joint (pigment F hq)).avg (cost F i) ≤ error q N (l i) * width N := by
  let P := joint (pigment F hq)
  have a : P.avg (initialCost F i) ≤ 2*(q:ℝ)*width N/N := by
    rw [show initialCost F i = (fun z => initialCost F i z) from rfl]
    unfold initialCost
    by_cases h : 0 < l i
    · simp only [P,dif_pos h]
      exact head_mean hm hq (pigment_level F hq i ⟨0,h⟩)
    · simp only [dif_neg h,Law.avg_const]
      positivity
  have v (j : Fin (l i)) : P.avg (jumpCost F i j) ≤ 2*width N*(price q/N) := by
    by_cases h : j.val+1 < l i
    · have eq : jumpCost F i j = stepError i q (F.row i j) (F.row i ⟨j.val+1,h⟩) :=
        funext fun _ => dif_pos h
      rw [eq]
      exact step_mean hm hq (pigment_level F hq i j) (pigment_level F hq i ⟨_,h⟩)
        (F.inc i (by exact Nat.lt_succ_self _))
    · have e : jumpCost F i j = fun _ => 0 := funext fun _ => dif_neg h
      rw [e,Law.avg_const]
      have p := price_pos q (Nat.cast_nonneg _)
      positivity
  have g := sum_le_card_nsmul univ _ _ (fun j _ => v j)
  rw [nsmul_eq_mul,card_univ,Fintype.card_fin] at g
  unfold cost
  rw [Law.avg_add,Law.avg_sum]
  exact (add_le_add a g).trans_eq (by unfold error;ring)

theorem good_sample (F : Tracks I l N q) (hm : 32 ≤ N) (hq : 0 < q) :
    ∃ z, ∀ i, cost F i z ≤ (∑ j, error q N (l j)) * width N := by
  let V := Cube N → Option I
  let P := joint (pigment F hq)
  let total (z : V) := ∑ j, cost F j z
  have b : P.avg total ≤ (∑ j, error q N (l j)) * width N := by
    unfold total
    rw [Law.avg_sum,sum_mul]
    exact sum_le_sum (fun j _ => mean_cost F hm hq j)
  have ex : ∃ z, total z ≤ P.avg total := by
    by_contra! e
    obtain ⟨z,hz,v⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ z, P.w z ≠ 0 by rw [P.total];simp)
    have p : 0 < P.w z := lt_of_le_of_ne (P.nn _) (Ne.symm v)
    have lt : P.avg (fun _ => P.avg total) < P.avg total :=
      sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (e x).le (P.nn _))
        ⟨z,hz,mul_lt_mul_of_pos_left (e z) p⟩
    rw [Law.avg_const] at lt
    exact lt_irrefl _ lt
  obtain ⟨z,e⟩ := ex
  exact ⟨z,fun i => (single_le_sum (fun j _ => cost_nn F j z) (mem_univ i)).trans
    (e.trans b)⟩

theorem ready (F : Tracks I l N q) (hm : 32 ≤ N) (hq : 0 < q) (d : I → ℕ)
    (small : ∀ i, (d i:ℝ)+(∑ j, error q N (l j))*width N ≤ (width N:ℝ)/q) :
    ∃ z cost, Ready F z cost d := by
  obtain ⟨z,good⟩ := good_sample F hm hq
  refine ⟨z,fun i j => jumpCost F i j z,fun _ _ => jump_nn _ _ _ _,?_,?_⟩
  · intro i j k e
    have fit : j.val+1 < l i := e ▸ k.isLt
    have same : (⟨_,fit⟩:Fin (l i)) = k := Fin.ext e.symm
    dsimp only
    unfold jumpCost
    rw [dif_pos fit,same]
    have a := (F.zone i k).2
    exact protects i hq (F.inc i (by omega)) (by omega) _
  · intro i h
    have k := good i
    rw [cost,initialCost,dif_pos h] at k
    linarith [(abs_le.mp (show |((painted z i (F.row i ⟨0,h⟩)).card:ℝ) - (width N:ℝ)/q| ≤
      (∑ j, error q N (l j)) * width N - ∑ j, jumpCost F i j z from
      le_sub_iff_add_le.mpr k)).1,small i]

end Moment
