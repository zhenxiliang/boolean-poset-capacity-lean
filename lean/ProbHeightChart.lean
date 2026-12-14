import ProbHeightTree

/-! Translate the boundary estimate into Hall bounds after shifting each
height separately. Charts can share target vertices at different heights. -/
namespace HeightRounding
open Finset BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

structure Charts (n H h d : ℕ) where
  J : Type
  [finite : Fintype J]
  D : J → Box
  fits : ∀ j, (D j).Fits (2^d * Box.base h)
  center : J → Fin H → Point → Cube n
  close : Cube n → Cube n → Prop
  refl : ∀ y, close y y
  near : ∀ j k z, z ∈ (D j).pts → ∀ w ∈ (D j).pts,
    z.1 ≤ w.1+1 → w.1 ≤ z.1+1 → z.2 ≤ w.2+1 → w.2 ≤ z.2+1 →
    close (center j k z) (center j k w)
  inj : ∀ k j z, z ∈ (D j).pts → ∀ i w, w ∈ (D i).pts →
    center j k z = center i k w → j = i ∧ z = w
  rise : ∀ j z, z ∈ (D j).pts → ∀ k l, k < l → ∀ y w,
    close (center j k z) y → close (center j l z) w → y ⊆ w

attribute [instance] Charts.finite

namespace Charts
variable {n H h d B : ℕ} (C : Charts n H h d)
variable {I Q : Type} [Fintype I] [Fintype Q]

def area := ∑ j, (C.D j).area

def safe (S : Finset (Cube n)) (v : Cube n) : ℝ :=
  if ∀ y, C.close v y → y ∈ S then 1 else 0
def border (S : Finset (Cube n)) (v : Cube n) : ℝ :=
  (if v ∈ S then 1 else 0) - C.safe S v

theorem safe_nn (S : Finset (Cube n)) (v : Cube n) : 0 ≤ C.safe S v := by
  unfold safe;split <;> simp

theorem border_bit (S : Finset (Cube n)) (v : Cube n) :
    C.border S v = 0 ∨ C.border S v = 1 := by
  unfold border safe
  split <;> split <;> try norm_num
  rename_i hv h
  exact False.elim (hv (h _ (C.refl v)))

theorem border_nn (S : Finset (Cube n)) (v : Cube n) : 0 ≤ C.border S v := by
  rcases C.border_bit S v with h|h <;> simp [h]

theorem test (S : Finset (Cube n)) (j : C.J) (k : Fin H) :
    (C.D j).Test (C.safe S ∘ C.center j k) (C.border S ∘ C.center j k) := by
  refine ⟨?_,fun z _ => C.border_bit _ _,?_⟩
  · intro z _
    simp only [Function.comp_apply,safe]
    split <;> simp
  · intro z hz w hw az aw x x' y y'
    have a := C.near j k z hz w hw x x' y y'
    have b := C.near j k w hw z hz x' x y' y
    simp only [Function.comp_apply,border,safe] at az aw ⊢
    split <;> split
    · rfl
    · rename_i h k'
      rw [if_pos (h _ a),if_neg k'] at aw
      norm_num at aw
    · rename_i h k'
      rw [if_pos (k' _ b),if_neg h] at az
      norm_num at az
    · rfl

theorem expand (k : Fin H) (f : Cube n → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ j, ∑ z ∈ (C.D j).pts, f (C.center j k z) ≤ ∑ x, f x := by
  let s := univ.sigma (fun j => (C.D j).pts)
  let F := fun a : Σ _j : C.J, Point => C.center a.1 k a.2
  have inj : Set.InjOn F (↑s) := by
    rintro ⟨j,z⟩ hz ⟨i,w⟩ hw eq
    obtain ⟨a,b⟩ := C.inj k j z (mem_sigma.mp hz).2 i w (mem_sigma.mp hw).2 eq
    subst i w
    rfl
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (s.image F))
    (fun x _ _ => hf x))
  rw [sum_image inj,sum_sigma']

private theorem assemble (hh : 1 ≤ h) (Hh : H ≤ h)
    (μ : Fin H → ℝ) (mn : ∀ k, 0 ≤ μ k) (ms : ∑ k, μ k ≤ 1) (S : Finset (Cube n)) :
    (∑ k, ∑ j, (μ k * (∑ z ∈ (C.D j).pts, C.safe S (C.center j k z)) +
      Box.err h (2^d * Box.base h) * (∑ z ∈ (C.D j).pts, C.border S (C.center j k z)))) ≤
      (S.card:ℝ) := by
  let a := ∑ v, C.safe S v
  let b := ∑ v, C.border S v
  have an : 0 ≤ a := sum_nonneg fun _ _ => C.safe_nn _ _
  have bn : 0 ≤ b := sum_nonneg fun _ _ => C.border_nn _ _
  have eq : a+b = (S.card:ℝ) := by
    unfold a b border
    rw [←sum_add_distrib]
    trans ∑ v, (if v ∈ S then (1:ℝ) else 0)
    · apply sum_congr rfl
      intro z _
      ring
    · simp
  have e : Box.err h (2^d * Box.base h) ≤ 1/(h:ℝ) := sub_le_self _ (by positivity)
  have up (k : Fin H) :
      (∑ j, (μ k * (∑ z ∈ (C.D j).pts, C.safe S (C.center j k z)) +
       Box.err h (2^d * Box.base h) * (∑ z ∈ (C.D j).pts, C.border S (C.center j k z)))) ≤
      μ k * a + 1/(h:ℝ)*b := by
    rw [sum_add_distrib,←mul_sum,←mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (C.expand _ _ (C.safe_nn S)) (mn k))
      (mul_le_mul e (C.expand _ _ (C.border_nn S))
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => C.border_nn _ _) (by positivity))
  apply (sum_le_sum fun k _ => up k).trans
  rw [sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,←mul_assoc,←eq]
  apply add_le_add (mul_le_of_le_one_left an ms) (mul_le_of_le_one_left bn _)
  rw [←mul_div_assoc,mul_one,div_le_one (by exact_mod_cast hh : (0:ℝ) < h)]
  exact_mod_cast Hh

/-- Once the coarse chart counts satisfy the density constraints, choose
all anchors and simultaneously certify every candidate-union Hall bound. -/
theorem anchors (hh : 1 ≤ h) (Hh : H ≤ h) (bp : (2*h)^400 ≤ B)
    (tile : I → C.J) (a : I → (Q × Fin H) → ℝ) (w : Weights a h B)
    (μ : (Q × Fin H) → ℝ) (mn : ∀ q, 0 ≤ μ q) (ms : ∀ q, ∑ k, μ (q,k) ≤ 1)
    (cap : ∀ j q, Box.sumAt tile a j q ≤ μ q * (C.D j).area) :
    ∃ p : I → Point, (∀ i, p i ∈ (C.D (tile i)).pts) ∧
      ∀ q (S : Finset (Cube n)),
        (∑ i, ∑ k, a i (q,k) * C.safe S (C.center (tile i) k (p i))) ≤ (S.card:ℝ) := by
  let T := fun j => {i // tile i = j}
  let A := fun j (i : T j) => a i.val
  have w' (j) : Weights (A j) h B :=
    ⟨fun i => w.nn i.val,fun i => w.total i.val,fun i => w.cap i.val,fun i => w.low i.val⟩
  have cap' (j q) : ∑ i, A j i q ≤ (C.D j).area + 6*h := by
    apply (cap j q).trans
    have b : μ q ≤ 1 := (single_le_sum (fun k _ => mn (q.1,k)) (mem_univ q.2)).trans (ms q.1)
    exact (mul_le_of_le_one_left (by unfold Box.area;positivity) b).trans
      (le_add_of_nonneg_right (by positivity))
  choose x hx xt using fun j => Box.distribute d hh (C.fits j) (A j) (w' j) bp (cap' j)
  let p := fun i => x (tile i) ⟨i,rfl⟩
  refine ⟨p,fun i => hx (tile i) ⟨i,rfl⟩,fun q S => ?_⟩
  apply le_trans _ (C.assemble hh Hh (fun k => μ (q,k)) (fun _ => mn _) (ms q) S)
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  rw [←Box.fiber_sum tile]
  apply sum_le_sum
  intro j _
  have eq : (∑ i : T j, a i.val (q,k) * C.safe S (C.center (tile i.val) k (p i.val))) =
      ∑ i : T j, A j i (q,k) * C.safe S (C.center j k (x j i)) := by
    apply sum_congr rfl
    rintro ⟨i,rfl⟩ _
    rfl
  rw [eq]
  apply (xt j (q,k) _ _ (C.test S j k)).trans
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ ((C.fits j).pos
    (Nat.mul_pos (by positivity) (by have := (Box.base_lower hh).1;omega)))).mpr (cap j (q,k)))
    (sum_nonneg fun _ _ => C.safe_nn _ _)

end Charts
end
end HeightRounding
