import LongClipped

/-! Disjoint radial rank bins with positive width and uniform mass margin. -/
namespace LongChains.Critical
open Real Filter Finset SymmetricChains
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1100000
variable {n N : ℕ} {x y t b : ℝ}

def bin (N : ℕ) (x y : ℝ) := ranks N (radius y N) \ ranks N (radius x N)

theorem nested (x y : ℝ) (le : x ≤ y) (N : ℕ) :
    ranks N (radius x N) ⊆ ranks N (radius y N) := by
  have h : radius x N ≤ radius y N :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right le (sqrt_nonneg _))
  intro i hi
  simp only [ranks,start,mem_Ico] at hi ⊢
  omega

theorem bin_disjoint {u : ℝ} (N : ℕ) (x v : ℝ) (le : y ≤ u) :
    Disjoint (bin N x y) (bin N u v) := by
  apply disjoint_left.mpr
  intro i hi hj
  exact (mem_sdiff.mp hj).2 (nested y u le N (mem_sdiff.mp hi).1)

theorem bin_count (hx : 0 ≤ x) (xy : x ≤ y) (lt : t < y-x) :
    ∀ᶠ N : ℕ in atTop, t*√(N:ℝ) ≤ (bin N x y).card := by
  have c := (radius_tends (hx.trans xy)).sub (radius_tends hx)
  filter_upwards [c.eventually (lt_mem_nhds lt),eventually_ge_atTop 1] with N h pos
  have q := card_sdiff_add_card_eq_card (nested x y xy N)
  rw [ranks_card,ranks_card] at q
  change (bin N x y).card + radius x N = radius y N at q
  rw [←sub_div,←q,Nat.cast_add,add_sub_cancel_right,lt_div_iff₀ (by positivity)] at h
  exact h.le

theorem bin_bound (hy : 0 < y) (lt : b < A y) :
    ∀ᶠ N : ℕ in atTop, ∀ j ∈ ranks N (radius y N),
      N/4 ≤ j ∧ j+N/4 ≤ N ∧ b*(width N:ℝ) ≤ N.choose j := by
  filter_upwards [sqrt_top.eventually (eventually_ge_atTop (2*y+2)),
    uniform_local hy.le,(error_tends (y+1)).eventually_lt_const (sub_pos.mpr lt),
    eventually_ge_atTop 1] with N room approx err pos
  intro j hj
  let d := radius y N
  have upper : (d:ℝ) ≤ y*√(N:ℝ) := Nat.floor_le (by positivity)
  have half : 2*d ≤ N := by
    have a : 2*(d:ℝ) ≤ (N:ℝ) := by
      have e := mul_le_mul_of_nonneg_right room (sqrt_nonneg (N:ℝ))
      nlinarith only [e,sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),upper,sqrt_nonneg (N:ℝ)]
    exact_mod_cast a
  have dp : 0 < d := by
    change j ∈ ranks N d at hj
    simp only [ranks,mem_Ico] at hj
    omega
  have range : N/4 ≤ j ∧ j+N/4 ≤ N := by
    change j ∈ ranks N d at hj
    simp only [ranks,start,mem_Ico] at hj
    omega
  have small := (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le d 1)).trans upper
  have u := (abs_le.mp (approx _ small)).1
  have r := A_mono (show 0 ≤ ((d-1:ℕ):ℝ)/√(N:ℝ) by positivity)
    ((div_le_iff₀ (by positivity)).mpr small)
  have value : b ≤ (layer N (d-1):ℝ)/width N := by linarith only [r,u,err]
  rw [le_div_iff₀ (width_pos _)] at value
  have eq : layer N (d-1) = N.choose (start N d) := by
    unfold layer start
    congr 1
    omega
  rw [eq] at value
  exact ⟨range.1,range.2,value.trans (Nat.cast_le.mpr (choose_inside (by omega) hj))⟩

theorem boxes (hn : 2 ≤ n) : Boxes (n^2) (binHeight n) (binWidth n) := by
  let x := fun i : Fin (n^2) => (i.val:ℝ)*mesh n
  let y := fun i : Fin (n^2) => ((i.val:ℝ)+1)*mesh n
  have p := mesh_pos hn
  have q := trim_range hn
  have size (i : Fin (n^2)) :
      ∀ᶠ N : ℕ in atTop, binWidth n*√(N:ℝ) ≤ (bin N (x i) (y i)).card := by
    apply bin_count (by unfold x; positivity) (by unfold x y; linarith)
    unfold x y binWidth
    nlinarith only [mul_lt_mul_of_pos_right q.2 p]
  have bounds (i : Fin (n^2)) :
      ∀ᶠ N : ℕ in atTop, ∀ j ∈ ranks N (radius (y i) N),
        N/4 ≤ j ∧ j+N/4 ≤ N ∧ binHeight n i*(width N:ℝ) ≤ N.choose j :=
    bin_bound (by unfold y; positivity) (mul_lt_of_lt_one_left (A_pos _) q.2)
  filter_upwards [eventually_all.mpr size,eventually_all.mpr bounds] with N s h
  refine ⟨fun i => bin N (x i) (y i),?_,fun i => ⟨s i,fun j hj => h i j (mem_sdiff.mp hj).1⟩⟩
  intro i j ne
  have sep (i j : Fin (n^2)) (lt : i < j) : y i ≤ x j :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val+1 ≤ j.val from lt)) p.le
  rcases lt_or_gt_of_ne ne with l|l
  · exact bin_disjoint N _ _ (sep i j l)
  · exact (bin_disjoint N _ _ (sep j i l)).symm

/-- The continuous cut test implies the finite input needed by the
    independent-color matching construction. -/
theorem finite_boxes {G : Type} [Fintype G] (p D : G → ℝ) (pp : ∀ g, 0 < p g)
    (cuts : ∀ S : Finset G, S.Nonempty → ∑ g ∈ S, p g * D g < J (∑ g ∈ S, p g)) :
    ∃ (L : ℕ) (b : Fin L → ℝ) (w : ℝ), (∀ i, 0 < b i) ∧ 0 < w ∧
      (∀ S : Finset G, S.Nonempty →
        ∑ g ∈ S, p g * D g < ∑ i, w * min (b i) (∑ g ∈ S, p g)) ∧ Boxes L b w := by
  have all : ∀ᶠ n : ℕ in atTop, ∀ S : Finset G, S.Nonempty →
      ∑ g ∈ S, p g * D g < ∑ i, binWidth n * min (binHeight n i) (∑ g ∈ S, p g) := by
    apply eventually_all.mpr
    intro S
    by_cases h : S.Nonempty
    · exact (cuts_eventually (sum_pos (fun g _ => pp g) h) (cuts S h)).mono fun _ v _ => v
    · exact Eventually.of_forall (fun _ q => (h q).elim)
  obtain ⟨n,h,good⟩ := ((eventually_ge_atTop 2).and all).exists
  exact ⟨n^2,binHeight n,binWidth n,fun i => mul_pos (trim_range h).1 (A_pos _),
    mul_pos (trim_range h).1 (mesh_pos h),good,boxes h⟩

#print axioms finite_boxes
end
end LongChains.Critical
