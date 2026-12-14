import ProbHeightLocal

/-! Rectangles and a bound on their oscillation in terms of boundary cells. -/
namespace HeightRounding
open Finset
open scoped Classical
noncomputable section

structure Seg where
  start : ℕ
  len : ℕ

def Seg.pts (a : Seg) := Ico a.start (a.start+a.len)
@[simp] theorem Seg.card (a : Seg) : a.pts.card = a.len := by simp [pts]
def Seg.half (a : Seg) : Bool → Seg
  | false => ⟨a.start,a.len/2⟩
  | true => ⟨a.start+a.len/2,a.len-a.len/2⟩

theorem Seg.mem_half (a : Seg) (i : ℕ) : i ∈ a.pts ↔
    i ∈ (a.half false).pts ∨ i ∈ (a.half true).pts := by
  simp only [pts,mem_Ico,half];omega

theorem Seg.half_sub (a : Seg) (b : Bool) : (a.half b).pts ⊆ a.pts := by
  intro i h
  rw [mem_half]
  cases b
  · exact Or.inl h
  · exact Or.inr h

theorem Seg.dis (a : Seg) : Disjoint (a.half false).pts (a.half true).pts := by
  apply disjoint_left.mpr
  intro i hi hj
  simp only [pts,mem_Ico,half] at *
  omega

theorem Seg.sum_split {X : Type} [AddCommMonoid X] (a : Seg) (f : ℕ → X) :
    ∑ x ∈ a.pts, f x = ∑ b, ∑ x ∈ (a.half b).pts, f x := by
  have e : a.pts = (a.half false).pts ∪ (a.half true).pts := by
    ext i;rw [mem_union,mem_half]
  rw [e,sum_union a.dis,Fintype.sum_bool,add_comm]

theorem Seg.const {X : Type} (a : Seg) (f : ℕ → X)
    (h : ∀ i ∈ a.pts, i+1 ∈ a.pts → f i = f (i+1))
    (i : ℕ) (hi : i ∈ a.pts) : f i = f a.start := by
  obtain ⟨l,u⟩ := mem_Ico.mp hi
  induction i,l using Nat.le_induction with
  | base => rfl
  | succ i e ih =>
    have hi : i ∈ a.pts := mem_Ico.mpr ⟨e,by omega⟩
    exact (h i hi (mem_Ico.mpr ⟨by omega,u⟩)).symm.trans (ih hi (by omega))

abbrev Point := ℕ × ℕ
abbrev Quad := Bool × Bool
structure Box where
  X : Seg
  Y : Seg

namespace Box
def pts (D : Box) := D.X.pts ×ˢ D.Y.pts
def area (D : Box) : ℝ := D.pts.card
def child (D : Box) (q : Quad) : Box := ⟨D.X.half q.1,D.Y.half q.2⟩

theorem child_sub (D : Box) (q : Quad) : (D.child q).pts ⊆ D.pts :=
  product_subset_product (D.X.half_sub _) (D.Y.half_sub _)

theorem split {X : Type} [AddCommMonoid X] (D : Box) (f : Point → X) :
    ∑ z ∈ D.pts, f z = ∑ q, ∑ z ∈ (D.child q).pts, f z := by
  rw [pts,sum_product,D.X.sum_split,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [child,pts,sum_product]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro x _
  exact D.Y.sum_split _

theorem area_sum (D : Box) : ∑ q, (D.child q).area = D.area := by
  simpa [area] using (D.split (fun _ => (1:ℝ))).symm

def Fits (D : Box) (u : ℕ) :=
  (u ≤ D.X.len ∧ D.X.len ≤ 2*u) ∧ u ≤ D.Y.len ∧ D.Y.len ≤ 2*u

variable {D : Box} {u : ℕ}

theorem Fits.child (fit : D.Fits (2*u)) (q : Quad) : (D.child q).Fits u := by
  rcases q with ⟨_|_,_|_⟩ <;> simp only [Fits,Box.child,Seg.half] at * <;> omega

theorem Fits.count (fit : D.Fits u) :
    u^2 ≤ D.pts.card ∧ D.pts.card ≤ (2*u)^2 := by
  rw [pts,card_product,Seg.card,Seg.card,sq,sq]
  exact ⟨Nat.mul_le_mul fit.1.1 fit.2.1,Nat.mul_le_mul fit.1.2 fit.2.2⟩

theorem Fits.bound (fit : D.Fits u) : (u:ℝ)^2 ≤ D.area := by
  unfold area;exact_mod_cast fit.count.1

theorem Fits.pos (fit : D.Fits u) (hu : 0 < u) : 0 < D.area :=
  lt_of_lt_of_le (by positivity) fit.bound

theorem Fits.small_child (fit : D.Fits (2*u)) (_hu : 2 ≤ u) (q : Quad) :
    (D.child q).area ≤ D.area/2 := by
  have ax : 3*(D.child q).X.len ≤ 2*D.X.len := by
    rcases q with ⟨_|_,_⟩ <;> simp only [Box.child,Seg.half,Fits] at * <;> omega
  have ay : 3*(D.child q).Y.len ≤ 2*D.Y.len := by
    rcases q with ⟨_,_|_⟩ <;> simp only [Box.child,Seg.half,Fits] at * <;> omega
  have e : 2*(D.child q).pts.card ≤ D.pts.card := by
    rw [pts,card_product,Seg.card,Seg.card,pts,card_product,Seg.card,Seg.card]
    nlinarith only [Nat.mul_le_mul ax ay,Nat.zero_le (D.X.len*D.Y.len)]
  rw [le_div_iff₀ (by norm_num),mul_comm]
  unfold area
  exact_mod_cast e

/-- A test with boundary marker g. On an unmarked adjacent pair its value
is constant. -/
structure Test (D : Box) (f g : Point → ℝ) : Prop where
  unit : ∀ z ∈ D.pts, 0 ≤ f z ∧ f z ≤ 1
  mark : ∀ z ∈ D.pts, g z = 0 ∨ g z = 1
  flat : ∀ z ∈ D.pts, ∀ w ∈ D.pts, g z = 0 → g w = 0 →
    z.1 ≤ w.1+1 → w.1 ≤ z.1+1 → z.2 ≤ w.2+1 → w.2 ≤ z.2+1 → f z = f w

variable {f g : Point → ℝ}

theorem Test.sub (h : D.Test f g) (q : Quad) : (D.child q).Test f g := by
  have s := D.child_sub q
  exact ⟨fun z hz => h.unit z (s hz),fun z hz => h.mark z (s hz),
    fun z hz w hw => h.flat z (s hz) w (s hw)⟩

theorem Test.nn (h : D.Test f g) (z) (hz : z ∈ D.pts) : 0 ≤ g z := by
  rcases h.mark z hz with e|e <;> simp [e]

private theorem stripe (a : Seg) (f g : ℕ → ℝ)
    (hi : ∀ i ∈ a.pts, g i = 0 ∨ g i = 1)
    (b : ∀ i ∈ a.pts, f i ≤ 1)
    (z : (∀ i ∈ a.pts, g i = 0) → ∀ i ∈ a.pts, f i = 0) :
    ∑ i ∈ a.pts, f i ≤ a.len * ∑ i ∈ a.pts, g i := by
  by_cases k : ∀ i ∈ a.pts, g i = 0
  · simp [sum_eq_zero (z k),sum_eq_zero k]
  push_neg at k
  obtain ⟨j,hj,h⟩ := k
  have e := (hi j hj).resolve_left h
  have lower : 1 ≤ ∑ i ∈ a.pts, g i := by
    rw [←e]
    apply single_le_sum _ hj
    intro i h'
    rcases hi i h' with y|y <;> simp [y]
  exact (sum_le_card_nsmul _ _ 1 b).trans
    (by simpa using mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg a.len : (0:ℝ) ≤ _))

/-- If there is an unmarked column, use its common value as baseline.
Otherwise each column contains a boundary cell. -/
theorem oscillation (fit : D.Fits u) (hp : 0 < u) (h : D.Test f g) :
    ∃ c : ℝ, ∑ z ∈ D.pts, |f z-c| ≤ 2*(u:ℝ) * ∑ z ∈ D.pts, g z := by
  have ny : D.Y.start ∈ D.Y.pts := mem_Ico.mpr ⟨le_rfl,by have := fit.2.1;omega⟩
  have gpos := sum_nonneg (s := D.pts) h.nn
  by_cases ex : ∃ x ∈ D.X.pts, ∀ y ∈ D.Y.pts, g (x,y) = 0
  · obtain ⟨a,ha,k⟩ := ex
    let c := f (a,D.Y.start)
    have col (y) (hy : y ∈ D.Y.pts) : f (a,y) = c := by
      apply D.Y.const (fun z => f (a,z)) _ y hy
      intro i hi hi'
      exact h.flat _ (mem_product.mpr ⟨ha,hi⟩) _ (mem_product.mpr ⟨ha,hi'⟩)
        (k _ hi) (k _ hi') (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
    refine ⟨c,?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show (D.X.len:ℝ) ≤ 2*u by exact_mod_cast fit.1.2) gpos)
    rw [pts,sum_product,sum_product,sum_comm,sum_comm (s:=D.X.pts),mul_sum]
    apply sum_le_sum
    intro y hy
    apply stripe
    · exact fun i hi => h.mark _ (mem_product.mpr ⟨hi,hy⟩)
    · intro x hx
      have a' := h.unit (a,D.Y.start) (mem_product.mpr ⟨ha,ny⟩)
      have b := h.unit (x,y) (mem_product.mpr ⟨hx,hy⟩)
      unfold c
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · intro row x hx
      have flat (i) (hi : i ∈ D.X.pts) : f (i,y) = f (D.X.start,y) := by
        apply D.X.const (fun z => f (z,y)) _ i hi
        intro l hl hl'
        exact h.flat _ (mem_product.mpr ⟨hl,hy⟩) _ (mem_product.mpr ⟨hl',hy⟩)
          (row _ hl) (row _ hl') (by dsimp;omega) (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
      rw [(flat x hx).trans ((flat a ha).symm.trans (col y hy)),sub_self,abs_zero]
  · refine ⟨0,?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show (D.Y.len:ℝ) ≤ 2*u by exact_mod_cast fit.2.2) gpos)
    rw [pts,sum_product,sum_product,mul_sum]
    apply sum_le_sum
    intro x hx
    apply stripe
    · exact fun y hy => h.mark _ (mem_product.mpr ⟨hx,hy⟩)
    · intro y hy
      have a := h.unit (x,y) (mem_product.mpr ⟨hx,hy⟩)
      simpa [abs_of_nonneg a.1] using a.2
    · exact fun k => False.elim (ex ⟨x,hx,k⟩)

end Box
end
end HeightRounding
