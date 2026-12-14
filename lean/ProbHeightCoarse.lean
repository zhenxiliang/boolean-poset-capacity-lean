import ProbHeightChart

/-! Distribute permutation intervals among the coarse rectangles. -/
namespace HeightRounding
open Finset BooleanExtensions TestRounding
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
variable {I X Q : Type} [Fintype I] [Fintype X] [Fintype Q] {m n H h r d t : ℕ}

variable (idx : X → I) (j : X → Fin H) (v : X → Cube r) (l : X → ℕ)

def piece (t : ℕ) (i : I) (σ : Perm m) (q : Label r m × Fin H) :=
  ∑ x, if idx x = i ∧ j x = q.2 then demand (v x) (l x) t q.1 σ else 0

omit [Fintype I] in
theorem piece_weights (small : ∀ i, (univ.filter fun x => idx x = i).card ≤ h)
    (lo : ∀ x, t ≤ l x) (hi : ∀ x, l x+t ≤ m) (ρ : I → Perm m) :
    Weights (fun i => piece idx j v l t i (ρ i)) h (size t) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i q
    apply sum_nonneg
    intro x _
    split
    · exact (demand_range _ _ _ _ _).1
    · exact le_rfl
  · intro i
    simp only [piece]
    rw [sum_comm]
    have eq (x : X) : (∑ q : Label r m × Fin H,
        if idx x = i ∧ j x = q.2 then demand (v x) (l x) t q.1 (ρ i) else 0) =
        if idx x = i then (1:ℝ) else 0 := by
      by_cases e : idx x = i
      · simp [e,Fintype.sum_prod_type,demand_total _ (lo x) (hi x)]
      · simp [e]
    simp only [eq,sum_boole]
    exact_mod_cast small i
  · intro i q
    apply le_trans _ (part_range (t:=t) idx v l small q.1 i (ρ i)).2
    rw [part,pile,sum_filter]
    apply sum_le_sum
    intro x _
    by_cases e : idx x = i <;> by_cases b : j x = q.2 <;>
      simp [e,b,(demand_range _ _ _ _ _).1]
  · intro i q
    unfold piece
    let S := univ.filter fun x =>
      (idx x = i ∧ j x = q.2) ∧ v x = q.1.1 ∧ allowed (l x) t (ρ i) q.1.2
    have eq : (∑ x, if idx x = i ∧ j x = q.2 then demand (v x) (l x) t q.1 (ρ i) else 0) =
        S.card * (1/(size t:ℝ)) := by
      rw [←nsmul_eq_mul,←sum_const,sum_filter]
      apply sum_congr rfl
      intro x _
      simp [demand,share,ite_and]
    rw [eq]
    intro ne
    have p : 1 ≤ S.card := Nat.pos_of_ne_zero (fun e => ne (by rw [e];simp))
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast p)

theorem integrate (ρ : I → Perm m) (t : ℕ) (z : Label r m) (F : I → Fin H → ℝ) :
    (∑ i, ∑ k, piece idx j v l t i (ρ i) (z,k) * F i k) =
      ∑ x, demand (v x) (l x) t z (ρ (idx x)) * F (idx x) (j x) := by
  simp only [piece,sum_mul,ite_mul,zero_mul,ite_and]
  simp_rw [sum_comm (α := X) (γ := Fin H)]
  rw [sum_comm (α := X)]
  simp

def profile (t : ℕ) (q : Label r m × Fin H) :=
  ∑ i, (fair (Perm m)).avg (fun σ => piece idx j v l t i σ q)

theorem profile_sum (lo : ∀ x, t ≤ l x) (hi : ∀ x, l x+t ≤ m) (z : Label r m) :
    ∑ k, profile idx j v l t (z,k) =
      ((requests v l z.1 z.2.card).card:ℝ) / (m.choose z.2.card:ℝ) := by
  have e (σ : Perm m) :
      (∑ i, ∑ k, piece idx j v l t i σ (z,k)) =
        ∑ x, demand (v x) (l x) t z σ := by
    simpa using integrate idx j v l (fun _ => σ) t z (fun _ _ => 1)
  rw [←part_avg idx v l lo hi]
  simp only [profile,Law.avg,TestRounding.mean]
  rw [sum_comm]
  simp_rw [sum_comm (γ := Fin H) (α := Perm m)]
  rw [sum_comm (α := Perm m),sum_comm (α := Perm m) (γ := I)]
  simp only [←mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [e,←part_sum idx v l z (fun _ => σ)]
  rfl

namespace Charts
variable (C : Charts n H h d)
def limit (C : Charts n H h d) (m t : ℕ) :=
  ((1 - (H:ℝ)*(h/(2^d * Box.base h:ℕ)^2)) * C.area - h) * volume m (gap t H)

theorem coarse (hh : 1 ≤ h) (Hh : H ≤ h) (pa : 0 < C.area)
    (small : ∀ i, (univ.filter fun x => idx x = i).card ≤ h)
    (lo : ∀ x, t ≤ l x) (hi : ∀ x, l x+t ≤ m)
    (bp : (2*h)^400 ≤ size t)
    (req : ∀ z : Label r m, ((requests v l z.1 z.2.card).card:ℝ) / (m.choose z.2.card:ℝ) ≤
      (1 - (H:ℝ)*(h/(2^d * Box.base h:ℕ)^2)) * C.area) :
    ∃ (ρ : I → Perm m) (tile : I → C.J) (p : I → Point),
      (∀ i, p i ∈ (C.D (tile i)).pts) ∧
      ∀ z : Label r m, ∀ S : Finset (Cube n),
        (∑ x, demand (v x) (l x) t z (ρ (idx x)) *
          C.safe S (C.center (tile (idx x)) (j x) (p (idx x)))) ≤ (S.card:ℝ) := by
  let A := fun i => piece idx j v l t (m:=m) i
  let P := fair (Perm m)
  let use := fun i (c : C.J × Perm m) (q : C.J × (Label r m × Fin H)) =>
    if c.1 = q.1 then A i c.2 q.2 else 0
  let pr := fun _i : I => fun c : C.J × Perm m => (C.D c.1).area / C.area * P.w c.2
  have prob : Blocks.Stochastic pr := by
    constructor
    · intro i c
      exact mul_nonneg (div_nonneg (by unfold Box.area;positivity) pa.le) (P.nn _)
    · intro i
      simp only [pr,Fintype.sum_prod_type,←mul_sum,P.total,mul_one,←sum_div]
      exact div_self pa.ne'
  have w (σ : Perm m) : Weights (fun i => A i σ) h (size t) :=
    piece_weights idx j v l small lo hi (fun _ => σ)
  have nn : ∀ i c q, 0 ≤ use i c q := by
    intro i c q
    unfold use
    split
    · exact (w c.2).nn _ _
    · exact le_rfl
  have am (i) (c : C.J × Perm m) : ∑ q, use i c q ≤ h := by
    rw [Fintype.sum_prod_type_right]
    simpa [use] using (w c.2).total i
  obtain ⟨b,_,bd⟩ := Blocks.float use (h:ℝ) (by positivity) nn am pr prob
  let tile := fun i => (b i).1
  let ρ := fun i => (b i).2
  let a := fun i => A i (ρ i)
  let u := 2^d * Box.base h
  let μ := fun q => profile idx j v l t (m:=m) q / C.area + h / (u:ℝ)^2
  have mn (q) : 0 ≤ μ q := by
    apply add_nonneg _ (by positivity)
    exact div_nonneg (sum_nonneg fun i _ =>
      sum_nonneg fun σ _ => mul_nonneg (P.nn σ) ((w σ).nn i q)) pa.le
  have ms (z : Label r m) : ∑ k, μ (z,k) ≤ 1 := by
    simp only [μ,sum_add_distrib,←sum_div,profile_sum idx j v l lo hi z,sum_const,
      nsmul_eq_mul,card_univ,Fintype.card_fin]
    rw [←le_sub_iff_add_le,div_le_iff₀ pa]
    rw [mul_div_assoc]
    exact req z
  have cap (e : C.J) (q : Label r m × Fin H) :
      Box.sumAt tile a e q ≤ μ q * (C.D e).area := by
    have lhs : ∑ i, use i (b i) (e,q) = Box.sumAt tile a e q := by
      unfold Box.sumAt
      rw [←sum_subtype (univ.filter (fun i => tile i = e)) (by simp) (fun i => a i q),sum_filter]
    have rhs : Blocks.load use pr (e,q) = (C.D e).area / C.area * profile idx j v l t q := by
      simp only [Blocks.load,use,pr,Fintype.sum_prod_type_right,mul_ite,mul_zero,
        sum_ite_eq',mem_univ,↓reduceIte,profile,Law.avg,←mul_assoc,mul_sum,P,A]
    have r := bd (e,q)
    rw [lhs,rhs] at r
    apply r.trans
    have up : (0:ℝ) < u := by
      have p : 0 < Box.base h := lt_of_lt_of_le (by decide) (Box.base_lower hh).1
      unfold u
      positivity
    have aux : (h:ℝ) ≤ h/(u:ℝ)^2 * (C.D e).area := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (C.fits e).bound (by positivity)
    unfold μ
    rw [add_mul]
    apply add_le_add _ aux
    exact le_of_eq (by ring)
  obtain ⟨p,hp,bound⟩ := C.anchors hh Hh bp tile a
    (piece_weights idx j v l small lo hi ρ) μ mn ms cap
  refine ⟨ρ,tile,p,hp,fun z S => ?_⟩
  rw [←integrate idx j v l ρ t z (fun i k => C.safe S (C.center (tile i) k (p i)))]
  exact bound z S

end Charts
end
end HeightRounding
