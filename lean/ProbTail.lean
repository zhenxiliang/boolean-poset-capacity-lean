import ProbLocal

/-! Two-sided concentration and simultaneous concentration with sparse dependencies. -/
namespace TestRounding
open Finset Real
open scoped Classical
noncomputable section
variable {I X J : Type*} [Fintype I] [Fintype X]

def score (f : I → X → ℝ) (x : I → X) := ∑ i, f i (x i)
def mean (p : I → Law X) (f : I → X → ℝ) := ∑ i, (p i).avg (f i)

private theorem oneTerm (p : Law X) (f : X → ℝ) {B t : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ B) (ht : |t| * B ≤ 1) :
    p.avg (fun x => exp (t * f x)) ≤ exp ((t + t^2 * B) * p.avg f) := by
  calc
    _ ≤ p.avg (fun x => (t + t^2 * B) * f x + 1) := by
      apply p.avg_le
      intro x
      obtain ⟨h,k⟩ := hf x
      have a : |t * f x| ≤ 1 := by
        rw [abs_mul,abs_of_nonneg h]
        exact (mul_le_mul_of_nonneg_left k (abs_nonneg _)).trans ht
      have b := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le a)).2
      nlinarith only [b,mul_le_mul_of_nonneg_left k (mul_nonneg (sq_nonneg t) h)]
    _ ≤ _ := by rw [Law.avg_add,Law.avg_scale,Law.avg_const]; exact add_one_le_exp _

theorem mgf (p : I → Law X) (f : I → X → ℝ) {B t : ℝ}
    (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ B) (ht : |t| * B ≤ 1) :
    (joint p).avg (fun x => exp (t * score f x)) ≤ exp ((t + t^2 * B) * mean p f) := by
  have fact : (joint p).avg (fun x => exp (t * score f x)) =
      ∏ i, (p i).avg (fun y => exp (t * f i y)) := by
    simp only [Law.avg, joint, score, mul_sum, exp_sum, ←prod_mul_distrib]
    exact (Fintype.prod_sum (fun i x => (p i).w x * exp (t * f i x))).symm
  rw [fact,mean,mul_sum,exp_sum]
  apply prod_le_prod
  · intro i _
    exact sum_nonneg fun x _ => mul_nonneg ((p i).nn _) (exp_pos _).le
  · exact fun i _ => oneTerm _ _ (hf i) ht

private theorem tail (p : I → Law X) (f : I → X → ℝ) {B U ε t : ℝ}
    (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ B) (hm : mean p f ≤ 2 * U)
    (hB : 0 < B) (hε : ε ≤ 1) (ht : |t| = ε/(4*B)) :
    (joint p).prob (fun x => |t| * (ε*U) ≤ t * (score f x - mean p f)) ≤
      exp (-(ε^2 * U / (8*B))) := by
  let a := t * mean p f + |t| * (ε*U)
  have h : |t| * B ≤ 1 := by rw [ht,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; nlinarith
  have upper : (t + t^2 * B) * mean p f ≤ -(ε^2 * U / (8*B)) + a := by
    have eq : t^2 * B * (2*U) = -(ε^2 * U / (8*B)) + |t| * (ε*U) := by
      rw [←sq_abs,ht]
      field_simp
      ring
    dsimp [a]
    linarith only [eq,mul_le_mul_of_nonneg_left hm (mul_nonneg (sq_nonneg t) hB.le)]
  apply le_of_mul_le_mul_right _ (exp_pos a)
  rw [←exp_add, mul_comm _ (exp a), Law.prob, ←Law.avg_scale]
  apply le_trans _ ((mgf p f hf h).trans (exp_le_exp.mpr upper))
  apply Law.avg_le
  intro x
  dsimp only
  split
  · rw [mul_one,exp_le_exp]
    unfold a
    linarith
  · rw [mul_zero]; exact (exp_pos _).le

/-- Formula (3) for arbitrary finite product laws, with the exact constant 8. -/
theorem concentration (p : I → Law X) (f : I → X → ℝ) {B U ε : ℝ}
    (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ B) (hm : mean p f ≤ 2 * U)
    (hB : 0 < B) (he : 0 < ε) (he' : ε ≤ 1) :
    (joint p).prob (fun x => ε * U < |score f x - mean p f|) ≤
      2 * exp (-(ε^2 * U / (8*B))) := by
  let t := ε/(4*B)
  have ht : 0 < t := by unfold t; positivity
  have l := tail p f hf hm hB he' (t := -t) (by rw [abs_neg,abs_of_pos ht])
  have r := tail p f hf hm hB he' (t := t) (abs_of_pos ht)
  rw [two_mul]
  apply le_trans _ (add_le_add l r)
  apply le_trans _ ((joint p).prob_union _ _)
  apply Law.prob_le
  intro x h
  rw [abs_neg,abs_of_pos ht,neg_mul,←mul_neg]
  rcases lt_abs.mp h with h|h
  · exact Or.inr (mul_le_mul_of_nonneg_left h.le ht.le)
  · exact Or.inl (mul_le_mul_of_nonneg_left (by linarith) ht.le)

variable [Fintype J]

/-- A family may have arbitrarily many events. Only the sizes of their coordinate
sets and the number of events per coordinate enter the bound. -/
theorem simultaneous (p : I → Law X) (f : J → I → X → ℝ)
    (s : J → Finset I) (hs : ∀ j i, i ∉ s j → ∀ x, f j i x = 0)
    (v : I → Finset J) (hv : ∀ j i, i ∈ s j → j ∈ v i)
    {a b d : ℕ} (hs' : ∀ j, (s j).card ≤ a) (hv' : ∀ i, (v i).card ≤ b)
    (hab : a * b ≤ d) (hd : 0 < d)
    (B U : J → ℝ) {ε z : ℝ}
    (hf : ∀ j i x, 0 ≤ f j i x ∧ f j i x ≤ B j)
    (hm : ∀ j, mean p (f j) ≤ 2 * U j) (hB : ∀ j, 0 < B j)
    (he : 0 < ε) (he' : ε ≤ 1) (hz : ∀ j, z ≤ ε^2 * U j / (8*B j))
    (hb : exp 1 * (2 * exp (-z)) * ((d:ℝ)+1) ≤ 1) :
    ∃ x : I → X, (∀ i, 0 < (p i).w (x i)) ∧
      ∀ j, |score (f j) x - mean p (f j)| ≤ ε * U j := by
  let A := fun j x => ε * U j < |score (f j) x - mean p (f j)|
  let N := fun j => (s j).biUnion v
  have ha : ∀ j, Local (s j) (A j) := by
    intro j x y h
    have eq : score (f j) x = score (f j) y := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ s j
      · rw [h i hi]
      · rw [hs j i hi,hs j i hi]
    simp only [A,eq]
  have hn : ∀ j k, k ∉ N j → k ≠ j → Disjoint (s j) (s k) := by
    intro j k h _
    exact disjoint_left.mpr fun i hi hk => h (mem_biUnion.mpr ⟨i,hi,hv k i hk⟩)
  have hc (j : J) : (N j).card ≤ d := calc
    _ ≤ ∑ i ∈ s j, (v i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ s j, b := sum_le_sum fun i _ => hv' i
    _ = (s j).card * b := by simp
    _ ≤ d := (Nat.mul_le_mul_right b (hs' j)).trans hab
  have hp (j : J) : (joint p).prob (A j) ≤ 2 * exp (-z) :=
    (concentration p (f j) (hf j) (hm j) (hB j) he he').trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (hz j))) (by norm_num))
  obtain ⟨x,hx,g⟩ := localLemma p A s ha N hn hd hc hb hp
  exact ⟨x,hx,fun j => not_lt.mp (g j)⟩

end
end TestRounding
