import TenDegrees

open TestRounding Finset BooleanExtensions SymmetricChains Slots
open scoped Classical
noncomputable section
namespace Moment
set_option maxHeartbeats 1400000
variable {I : Type} [Fintype I] {N q l r : ℕ} {length : I → ℕ}

def prob (N q l : ℕ) : ℝ := (width N:ℝ) / q / N.choose l

theorem width_pos (N) : 0 < (width N:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))

theorem prob_floor (hq : 0 < q) (ln : l ≤ N) : 1/(q:ℝ) ≤ prob N q l := by
  have c : (0:ℝ) < N.choose l := Nat.cast_pos.mpr (Nat.choose_pos ln)
  unfold prob
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right ((one_le_div c).mpr (by exact_mod_cast Nat.choose_le_middle _ _))
    (by positivity)

def hue (F : Tracks I length N q) (X : Cube N) (i : I) : ℝ :=
  if ∃ j, F.row i j = X.card then prob N q X.card else 0

theorem hue_bound (F : Tracks I length N q) (hq : 0 < q) (X : Cube N) :
    ∑ i, hue F X i ≤ 1 := by
  have le : X.card ≤ N := by simpa using card_le_univ X
  have pos : (0:ℝ) < N.choose X.card := Nat.cast_pos.mpr (Nat.choose_pos le)
  simp only [hue,← sum_filter,sum_const,nsmul_eq_mul,prob]
  rw [← mul_div_assoc,div_le_iff₀ pos,one_mul,← mul_div_assoc,
    div_le_iff₀ (by positivity),mul_comm _ (q:ℝ)]
  exact_mod_cast F.room X.card

def pigment (F : Tracks I length N q) (hq : 0 < q) (X : Cube N) : Law (Option I) where
  w := fun j => Option.elim j (1-∑ i,hue F X i) (hue F X)
  nn := by
    rintro (_|i)
    · exact sub_nonneg.mpr (hue_bound _ hq X)
    change 0 ≤ hue F X i
    unfold hue prob
    split <;> positivity
  total := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _

structure Painted (P : Cube N → Law (Option I)) (i : I) (q l : ℕ) : Prop where
  on_level : ∀ X ∈ layer N l, (P X).w (some i) = prob N q l
  low : N/4 ≤ l
  high : l+N/4 ≤ N

theorem pigment_level (F : Tracks I length N q) (hq : 0 < q) (i) (j) :
    Painted (pigment F hq) i q (F.row i j) := by
  refine ⟨?_,(F.zone i j).1,(F.zone i j).2⟩
  intro X h
  change hue F X i = _
  rw [hue,mem_layer.mp h,if_pos ⟨j,rfl⟩]

variable {P : Cube N → Law (Option I)} {i : I}

theorem Painted.le (x : Painted P i q l) : prob N q l ≤ 1 := by
  obtain ⟨Y,hy⟩ := card_pos.mp (show 0 < (layer N l).card by
    rw [layer_size];exact Nat.choose_pos (by have := x.high;omega))
  rw [← x.on_level Y hy,← (P Y).total]
  exact single_le_sum (f:=(P Y).w) (fun v _ => (P Y).nn v) (mem_univ (some i))

def coeff (N q l r : ℕ) := 1 / (((N-l).choose (r-l):ℝ) * prob N q r)

theorem rates (hq : 0 < q) (lr : l < r) (rn : r ≤ N) :
    0 < coeff N q l r ∧
    coeff N q l r * ((N-l).choose (r-l):ℝ) * prob N q r = 1 ∧
    coeff N q l r * (r.choose l:ℝ) * prob N q l = 1 := by
  have p := lt_of_lt_of_le (show 0 < 1/(q:ℝ) by positivity) (prob_floor hq rn)
  have d : (0:ℝ) < (N-l).choose (r-l) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have l0 : 0 < (N.choose l:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have r0 : 0 < (N.choose r:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos rn)
  have eq : (r.choose l:ℝ)*prob N q l = ((N-l).choose (r-l):ℝ)*prob N q r := by
    have a := Nat.choose_mul rn lr.le
    have b : (N.choose r:ℝ)*r.choose l = N.choose l*((N-l).choose (r-l):ℝ) := by exact_mod_cast a
    unfold prob
    field_simp
    linear_combination (width N:ℝ)*q*b
  unfold coeff
  rw [mul_assoc _ _ (prob N q l),eq,mul_assoc _ _ (prob N q r),one_div_mul_cancel (by positivity)]
  exact ⟨by positivity,rfl,rfl⟩

theorem deg_bound {w a : ℝ} {d : ℕ} (wp : 0 < w) (qp : 0 < q)
    (floor : 1/(q:ℝ) ≤ a) (norm : w*(d:ℝ)*a=1) : (d:ℝ)*w ≤ q := by
  have t := mul_le_mul_of_nonneg_left floor (show 0 ≤ w*d by positivity)
  rwa [mul_one_div,div_le_iff₀ (by positivity),norm,one_mul,mul_comm] at t

theorem near_bound {w : ℝ} (wp : 0 < w) (hm : 32 ≤ N) (hi : r + N/4 ≤ N)
    (lr : l < r) (bound : ((N-l).choose (r-l):ℝ)*w ≤ q) : w*N ≤ 8*q := by
  have p := Route.choose_middle (by omega : 1 ≤ r-l) (by omega : r-l+1 ≤ N-l)
  rw [Nat.choose_one_right] at p
  have e : (N:ℝ) ≤ 8*((N-l).choose (r-l):ℝ) := by exact_mod_cast (by omega : N ≤ 8*(N-l).choose (r-l))
  nlinarith

theorem far_bound {w : ℝ} (wp : 0 < w) (hm : 32 ≤ N) (hi : r + N/4 ≤ N)
    (lr : l+2 ≤ r) (bound : ((N-l).choose (r-l):ℝ)*w ≤ q) :
    w*(N:ℝ)^2 ≤ 128*q := by
  have p := Route.choose_middle (by omega : 2 ≤ r-l) (by omega : r-l+2 ≤ N-l)
  rw [Nat.choose_two_right] at p
  have e : N^2 ≤ 128*(N-l).choose (r-l) := by
    have e : (N-l)*(N-l-1) ≤ 2*(N-l).choose (r-l)+1 := by omega
    have a := Nat.mul_le_mul (by omega : N ≤ 6*(N-l)) (by omega : N ≤ 6*(N-l-1))
    have f : 1 ≤ (N-l).choose (r-l) := Nat.choose_pos (by omega)
    nlinarith
  have e' : (N:ℝ)^2 ≤ 128*((N-l).choose (r-l):ℝ) := by exact_mod_cast e
  nlinarith
end Moment
