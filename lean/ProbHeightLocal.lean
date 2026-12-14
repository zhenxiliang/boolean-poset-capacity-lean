import ProbHeightLarge

/-! Local rounding on a terminal rectangle. The test set has no cardinality
bound. Only nonzero coefficients create dependencies. -/
namespace HeightRounding
open Finset TestRounding Real
open scoped Classical
noncomputable section

variable {I Q W : Type} [Fintype I] [Fintype Q] [Fintype W] {B h V : ℕ}

structure Weights (a : I → Q → ℝ) (h B : ℕ) : Prop where
  nn : ∀ i q, 0 ≤ a i q
  total : ∀ i, ∑ q, a i q ≤ h
  cap : ∀ i q, a i q ≤ h / (B:ℝ)
  low : ∀ i q, a i q ≠ 0 → 1/(B:ℝ) ≤ a i q

private theorem support_size {X : Type} [Fintype X] {f : X → ℝ}
    (bp : 0 < B) (k : ℕ) (hn : ∀ x, 0 ≤ f x)
    (hs : ∑ x, f x ≤ k) (hl : ∀ x, f x ≠ 0 → 1/(B:ℝ) ≤ f x) :
    (univ.filter fun x => f x ≠ 0).card ≤ k*B := by
  let S := univ.filter fun x => f x ≠ 0
  have p : (0:ℝ) < B := by exact_mod_cast bp
  have u : (S.card:ℝ) * (1/(B:ℝ)) ≤ k := calc
    _ = ∑ _x ∈ S, 1 / (B:ℝ) := by simp
    _ ≤ ∑ x ∈ S, f x := sum_le_sum fun x hx => hl _ (mem_filter.mp hx).2
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hn x)).trans hs
  rw [←mul_div_assoc,mul_one,div_le_iff₀ p] at u
  exact_mod_cast u

private def deps (V B h : ℕ) := 2*V*B*(h*B*V)

private theorem exp_upper : exp 1 ≤ 4 := by
  have a : exp (1/2) ≤ 2 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  rw [show (1:ℝ)=1/2+1/2 by norm_num,exp_add]
  nlinarith [exp_pos (1/2)]

private theorem local_small (hh : 1 ≤ h) (bv : V ≤ (2*h)^20) (bp : (2*h)^400 ≤ B) :
    exp 1 * (2 * exp (-((B:ℝ)/(2*h)^55))) * ((deps V B h:ℝ)+1) ≤ 1 := by
  let u := 2*(h:ℝ)
  have hp : (1:ℝ) ≤ h := by exact_mod_cast hh
  have u2 : 2 ≤ u := by unfold u;linarith
  have u1 : 1 ≤ u := by linarith
  have u0 : 0 < u := by linarith
  have b : u^400 ≤ (B:ℝ) := by unfold u; exact_mod_cast bp
  have v : (V:ℝ) ≤ u^20 := by unfold u; exact_mod_cast bv
  have k : 1 ≤ (B:ℝ) := (one_le_pow₀ u1).trans b
  have d : (deps V B h:ℝ) ≤ u^42 * B^2 := by
    unfold deps
    push_cast
    calc
      _ ≤ u*u^20*B*(u*B*u^20) := by gcongr; unfold u;linarith
      _ = _ := by ring
  have a : 1 ≤ u^42 * B^2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ u1) (one_le_pow₀ k)
  let z := (B:ℝ)/u^55
  have e : 16 * (u^42 * B^2) ≤ exp z := calc
    _ ≤ (z/4)^4 := by
      have ub : u^300 ≤ (B:ℝ)^2 := by
        apply (pow_le_pow_right₀ u1 (by decide : 300 ≤ 400)).trans
        exact b.trans (le_self_pow₀ k (by decide))
      have aux : 4096*u^262 ≤ (B:ℝ)^2 := calc
        _ ≤ u^12*u^262 := mul_le_mul_of_nonneg_right
          (by exact (show (4096:ℝ) ≤ 2^12 by norm_num).trans <| pow_le_pow_left₀ (by norm_num) u2 12) (by positivity)
        _ ≤ _ := by rw [←pow_add]; exact (pow_le_pow_right₀ u1 (by decide : 12+262 ≤ 300)).trans ub
      unfold z
      field_simp
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right aux (sq_nonneg (B:ℝ))]
    _ ≤ exp (z/4)^4 := pow_le_pow_left₀ (by unfold z;positivity)
      (by linarith [add_one_le_exp (z/4)]) 4
    _ = _ := by rw [←exp_nat_mul];push_cast;ring_nf
  change exp 1 * (2 * exp (-z)) * ((deps V B h:ℝ)+1) ≤ 1
  rw [exp_neg]
  calc
    _ = exp 1 * 2 * ((deps V B h:ℝ)+1) / exp z := by ring
    _ ≤ 1 := by
      rw [div_le_iff₀ (exp_pos _),one_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right exp_upper
        (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans (by linarith)

private theorem local_rate (hh : 1 ≤ h) (vp : 0 < V) (bv : V ≤ (2*h)^20)
    (bp : (2*h)^400 ≤ B) :
    (B:ℝ)/(2*h)^55 ≤ (1/(8*(h:ℝ)*V))^2 * 1 / (8*(h/(B:ℝ))) := by
  let u := 2*(h:ℝ)
  have hp : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hp' : (0:ℝ) < h := by exact_mod_cast hh
  have v : (V:ℝ) ≤ u^20 := by unfold u; exact_mod_cast bv
  have v' : (0:ℝ) < V := by exact_mod_cast vp
  have u2 : 2 ≤ u := by unfold u;linarith
  have b' : (0:ℝ) < B := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) bp)
  have e : (8*(h:ℝ)*V)^2 * (8*h) ≤ u^55 := calc
    _ ≤ (u^3*u*u^20)^2 * (u^3*u) := by
      have a : (8:ℝ) ≤ u^3 := by exact (show (8:ℝ) ≤ 2^3 by norm_num).trans <| pow_le_pow_left₀ (by norm_num) u2 3
      have hle : (h:ℝ) ≤ u := by unfold u;linarith
      gcongr
    _ = u^52 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  change (B:ℝ)/u^55 ≤ _
  have u0 : 0 < u := by linarith
  field_simp
  gcongr

/-- Randomly locate one component in each row of a finite table. Every
coordinate at every location is within 1/(8hV) of its average. -/
theorem terminal [Nonempty W] (hh : 1 ≤ h)
    (bv : Fintype.card W ≤ (2*h)^20) (bp : (2*h)^400 ≤ B)
    (a : I → Q → ℝ) (wa : Weights a h B) (mass : ∀ q, ∑ i, a i q ≤ 2 * Fintype.card W) :
    ∃ f : I → W, ∀ q y, |(∑ i, if f i = y then a i q else 0) -
      (∑ i, a i q) / Fintype.card W| ≤ 1/(8*(h:ℝ)*Fintype.card W) := by
  let V := Fintype.card W
  have vp : 0 < V := Fintype.card_pos
  have p : (0:ℝ) < V := Nat.cast_pos.mpr vp
  have b : 0 < B := lt_of_lt_of_le (by positivity) bp
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  let S := fun z : Q × W => univ.filter fun i => a i z.1 ≠ 0
  let T := fun i => (univ.filter fun q => a i q ≠ 0) ×ˢ (univ : Finset W)
  let F := fun (z : Q × W) (i : I) (y : W) => if y = z.2 then a i z.1 else 0
  have hs : ∀ z i, i ∉ S z → ∀ y, F z i y = 0 := by
    intro z i hi y
    have e : a i z.1 = 0 := by simpa [S] using hi
    simp [F,e]
  have ht : ∀ z i, i ∈ S z → z ∈ T i := by
    intro z i hi
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,mem_univ _⟩
  have sn : ∀ z, (S z).card ≤ 2*V*B := fun z => support_size b (2*V)
    (fun i => wa.nn i z.1) (by push_cast;exact mass _) (fun i => wa.low i z.1)
  have tn (i : I) : (T i).card ≤ h*B*V := by
    rw [show T i = _ from (rfl : T i = _ ×ˢ _),card_product,card_univ]
    exact Nat.mul_le_mul_right _ (support_size b h (wa.nn i) (wa.total i) (wa.low i))
  have hf : ∀ z i y, 0 ≤ F z i y ∧ F z i y ≤ h/(B:ℝ) := by
    intro z i y
    unfold F
    split
    · exact ⟨wa.nn _ _,wa.cap _ _⟩
    · exact ⟨le_rfl,by positivity⟩
  have avg (z : Q × W) : TestRounding.mean (fun _ => fair W) (F z) = (∑ i, a i z.1) / V := by
    simp [F,TestRounding.mean,fair,Law.avg,mul_ite,←mul_sum,V,div_eq_inv_mul]
  have av (z : Q × W) : TestRounding.mean (fun _ => fair W) (F z) ≤ 2 * 1 := by
    rw [avg,mul_one,div_le_iff₀ p]
    exact mass _
  have ep : 1/(8*(h:ℝ)*V) ≤ 1 := by
    have hv : (1:ℝ) ≤ V := by exact_mod_cast vp
    have hu : (1:ℝ) ≤ h := by exact_mod_cast hh
    exact div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le (by linarith) hv)
  obtain ⟨f,_,bd⟩ := simultaneous (fun _ => fair W) F S hs T ht sn tn
    (le_rfl : 2*V*B*(h*B*V) ≤ deps V B h) (by positivity)
    (fun _ => h/(B:ℝ)) (fun _ => 1) hf av (by intros;positivity)
    (by positivity) ep (fun _ => local_rate hh vp bv bp) (local_small hh bv bp)
  refine ⟨f,fun q y => ?_⟩
  have e := bd (q,y)
  rw [avg,mul_one] at e
  exact e

end
end HeightRounding
