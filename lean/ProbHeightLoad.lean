import ProbHeightAssign
import ProbSample

/-! The load on one complete label and its sparse set of dependencies. -/
namespace HeightRounding
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
variable {I X : Type} [Fintype I] [Fintype X] {r m t h : ℕ}

abbrev Label (r m : ℕ) := Cube r × Cube m

def demand (v : Cube r) (k t : ℕ) (z : Label r m) (σ : Perm m) :=
  if v = z.1 then share k t σ z.2 else 0

theorem demand_range (v : Cube r) (k t : ℕ) (z : Label r m) (σ : Perm m) :
    0 ≤ demand v k t z σ ∧ demand v k t z σ ≤ 1 / (size t:ℝ) := by
  unfold demand
  split
  · exact share_range _ _ _ _
  · exact ⟨le_rfl,by positivity⟩

theorem demand_total {k : ℕ} (v : Cube r) (lo : t ≤ k) (hi : k+t ≤ m) (σ : Perm m) :
    ∑ z : Label r m, demand v k t z σ = 1 := by
  rw [Fintype.sum_prod_type_right]
  simpa [demand] using share_mass lo hi σ

theorem demand_pos {k : ℕ} {v : Cube r} {z : Label r m} {σ : Perm m}
    (p : 0 < demand v k t z σ) : v = z.1 ∧ 0 < share k t σ z.2 := by
  unfold demand at p
  split at p
  · exact ⟨by assumption,p⟩
  · linarith

theorem demand_avg {k : ℕ} (v : Cube r) (lo : t ≤ k) (hi : k+t ≤ m) (z : Label r m) :
    (fair (Perm m)).avg (demand v k t z) =
      if v = z.1 ∧ k = z.2.card then 1 / (m.choose z.2.card:ℝ) else 0 := by
  unfold demand
  by_cases he : v = z.1
  · simpa [demand,he] using share_average lo hi z.2
  · simp [demand,he]

variable (idx : X → I) (v : X → Cube r) (l : X → ℕ)

def part (t : ℕ) (z : Label r m) (i : I) (σ : Perm m) :=
  pile idx i (fun x => demand (v x) (l x) t z σ)

omit [Fintype I] in
theorem part_range (small : ∀ i, (univ.filter fun x => idx x = i).card ≤ h)
    (z : Label r m) (i : I) (σ : Perm m) :
    0 ≤ part idx v l t z i σ ∧ part idx v l t z i σ ≤ h / (size t:ℝ) := by
  refine ⟨pile_nn fun x => (demand_range _ _ _ _ _).1,?_⟩
  apply (sum_le_card_nsmul _ _ (1/(size t:ℝ)) fun x _ => (demand_range _ _ _ _ _).2).trans
  rw [nsmul_eq_mul,←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast small i) (by positivity)

theorem part_sum (z : Label r m) (ρ : I → Perm m) :
    score (part idx v l t z) ρ = ∑ x, demand (v x) (l x) t z (ρ (idx x)) := by
  rw [←pile_total idx]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x hx
  dsimp only
  rw [(mem_filter.mp hx).2]

theorem part_avg (lo : ∀ x, t ≤ l x) (hi : ∀ x, l x+t ≤ m) (z : Label r m) :
    TestRounding.mean (fun _ => fair (Perm m)) (part idx v l t z) =
      ((requests v l z.1 z.2.card).card:ℝ) / (m.choose z.2.card:ℝ) := by
  let Q := fair (Perm m)
  let F := fun x => demand (v x) (l x) t z
  have e : TestRounding.mean (fun _ => Q) (part idx v l t z) = ∑ x, Q.avg (F x) := by
    rw [←pile_total idx]
    apply sum_congr rfl
    intro i _
    unfold part Law.avg pile F
    simp only [mul_sum]
    rw [sum_comm]
  rw [e]
  have a (x : X) : Q.avg (F x) =
      if v x = z.1 ∧ l x = z.2.card then 1/(m.choose z.2.card:ℝ) else 0 :=
    demand_avg _ (lo x) (hi x) z
  simp only [a,←sum_filter,sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,requests]

def uses (z : Label r m) := (requests v l z.1 z.2.card).image idx

def affects (m : ℕ) (i : I) :=
  ((univ.filter fun x => idx x = i).image v) ×ˢ (univ : Finset (Cube m))

omit [Fintype I] in
theorem no_use (z : Label r m) (i : I) (a : i ∉ uses idx v l z) (σ : Perm m) :
    part idx v l t z i σ = 0 := by
  apply sum_eq_zero
  intro x hx
  by_contra h
  have p := demand_pos (lt_of_le_of_ne (demand_range (v x) (l x) t z σ).1 (Ne.symm h))
  exact a (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,p.1,(share_card p.2).symm⟩,
    (mem_filter.mp hx).2⟩)

omit [Fintype I] in
theorem affects_of_use (z : Label r m) (i : I) (a : i ∈ uses idx v l z) :
    z ∈ affects idx v m i := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp a
  exact mem_product.mpr ⟨mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩,
    (mem_filter.mp hx).2.1⟩,mem_univ _⟩

omit [Fintype I] in
theorem affects_count (small : ∀ i, (univ.filter fun x => idx x = i).card ≤ h)
    (m : ℕ) (i : I) : (affects idx v m i).card ≤ h * 2^m := by
  rw [affects,card_product,card_univ,Fintype.card_finset,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (card_image_le.trans (small i))

private theorem exp_small (hm : 8 ≤ m) :
    exp 1 * (2 * exp (-(12*(m:ℝ)))) * (((2^(3*m):ℕ):ℝ)+1) ≤ 1 := by
  have b : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have c : (2:ℝ)^(3*m)+1 ≤ exp (3*m+1) := calc
    _ ≤ 2^(3*m) * (2:ℝ) := by linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=3*m)]
    _ ≤ (exp 1)^(3*m) * exp 1 := mul_le_mul (pow_le_pow_left₀ (by norm_num) b _) b
      (by norm_num) (by positivity)
    _ = _ := by rw [←exp_nat_mul,←exp_add];push_cast;ring_nf
  push_cast
  calc
    _ ≤ exp 1 * (exp 1 * exp (-(12*(m:ℝ)))) * exp (3*m+1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b
        (by positivity)) (by positivity)) c (by positivity) (by positivity)
    _ ≤ 1 := by
      rw [←exp_add,←exp_add,←exp_add,exp_le_one_iff]
      have : (8:ℝ) ≤ m := by exact_mod_cast hm
      linarith

private theorem exponent (hm : 8 ≤ m) (hh : 1 ≤ h) (hb : 100*h*m^3 ≤ 2^t) :
    12*(m:ℝ) ≤ (1/(m:ℝ))^2 * 1 / (8 * (h / (size t:ℝ))) := by
  have mp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have sp := size_pos t
  have z : 100*(h:ℝ)*m^3 ≤ size t := by exact_mod_cast hb.trans (size_lower t)
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [z,show 0 ≤ (h:ℝ)*m^3 by positivity]

/-- Every label has load at most one, simultaneously even when the set of
prefixes is arbitrarily large. -/
theorem permutations (hm : 8 ≤ m) (hh : 1 ≤ h) (hb : 100*h*m^3 ≤ 2^t)
    (ht : t ≤ m) (small : ∀ i, (univ.filter fun x => idx x = i).card ≤ h)
    (lo : ∀ x, t ≤ l x) (hi : ∀ x, l x+t ≤ m)
    (load : ∀ u j, j ≤ m → ((requests v l u j).card:ℝ) ≤
      (1-2/(m:ℝ))*m.choose j) :
    ∃ ρ : I → Perm m, ∀ z : Label r m, ∑ x, demand (v x) (l x) t z (ρ (idx x)) ≤ 1 := by
  have mp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have c (z : Label r m) : z.2.card ≤ m := by simpa using card_le_univ z.2
  have avg (z : Label r m) :
      TestRounding.mean (fun _ => fair (Perm m)) (part idx v l t z) ≤ 1-2/(m:ℝ) := by
    rw [part_avg idx v l lo hi]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (c z)))).mpr (load _ _ (c z))
  have s (z : Label r m) : (uses idx v l z).card ≤ 2^m := by
    apply card_image_le.trans
    apply le_trans _ (Nat.choose_le_two_pow m z.2.card (by omega)).le
    have a := (load z.1 _ (c z)).trans (mul_le_of_le_one_left
      (by positivity) (sub_le_self _ (by positivity)))
    exact_mod_cast a
  have hh' : h ≤ 2^m := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
    have p : 1 ≤ m^3 := Nat.one_le_pow _ _ (by omega)
    exact (le_trans (show h ≤ 100*h by omega) (Nat.le_mul_of_pos_right _ p)).trans hb
  have b : 2^m * (h * 2^m) ≤ 2^(3*m) := by
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh')).trans
    rw [←pow_add,←pow_add,show m+(m+m) = 3*m by omega]
  obtain ⟨ρ,_,bd⟩ := simultaneous (fun _ => fair (Perm m)) (part idx v l t)
    (uses idx v l) (no_use idx v l) (affects idx v m) (affects_of_use idx v l)
    s (affects_count idx v small m) b (by positivity)
    (fun _ => h / (size t:ℝ)) (fun _ => 1)
    (part_range idx v l small) (fun z => by
      dsimp only; exact (avg z).trans (by linarith [show (0:ℝ) ≤ 2/m by positivity]))
    (fun _ => div_pos hp (size_pos t))
    (one_div_pos.mpr mp) (div_le_self zero_le_one m1) (fun _ => exponent hm hh hb) (exp_small hm)
  refine ⟨ρ,fun z => ?_⟩
  have a := (abs_le.mp (bd z)).2
  rw [part_sum] at a
  have av := avg z
  simp only [div_eq_mul_inv] at a av
  linarith only [a,av,show (0:ℝ) ≤ (m:ℝ)⁻¹ by positivity]

end
end HeightRounding
