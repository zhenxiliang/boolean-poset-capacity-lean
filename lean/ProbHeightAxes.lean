import ProbHeightHall
import SharpChains

/-! Each chain loses its height shift only once. Subdivide the remaining
anchor interval into pieces of length between u and 2u. -/
namespace HeightRounding
open Finset BooleanExtensions SymmetricChains
open scoped Classical
noncomputable section

namespace Seg

def slice (a u : ℕ) (j : Fin (a/u)) : Seg :=
  ⟨u*j.val,u + if j.val+1 = a/u then a%u else 0⟩

variable {a u : ℕ}

theorem slice_len (hu : 0 < u) (j : Fin (a/u)) :
    u ≤ (slice a u j).len ∧ (slice a u j).len ≤ 2*u := by
  have := Nat.mod_lt a hu
  unfold slice
  dsimp only; split <;> omega

theorem slice_lt {j : Fin (a/u)} {x : ℕ} (hx : x ∈ (slice a u j).pts) : x < a := by
  obtain ⟨_,hi⟩ := mem_Ico.mp hx
  have e := Nat.div_add_mod a u
  have f := Nat.mul_le_mul_left u j.isLt
  rw [Nat.mul_succ] at f
  simp only [slice] at hi
  split at hi <;> omega

private theorem slice_before {i j : Fin (a/u)} {x y : ℕ} (lt : i < j)
    (hx : x ∈ (slice a u i).pts) (hy : y ∈ (slice a u j).pts) : x < y := by
  have h : i.val+1 < a/u := lt_of_le_of_lt lt j.isLt
  have b := Nat.mul_le_mul_left u (show i.val+1 ≤ j.val from lt)
  rw [Nat.mul_succ] at b
  have l := (mem_Ico.mp hx).2
  have r := (mem_Ico.mp hy).1
  simp only [slice,if_neg h.ne,add_zero] at l r
  omega

theorem slice_unique {i j : Fin (a/u)} {x : ℕ}
    (hx : x ∈ (slice a u i).pts) (hy : x ∈ (slice a u j).pts) : i = j := by
  rcases lt_trichotomy i j with l|e|l
  · exact (lt_irrefl x (slice_before l hx hy)).elim
  · exact e
  · exact (lt_irrefl x (slice_before l hy hx)).elim

theorem slice_total (hu : 0 < u) (ha : u ≤ a) : ∑ j, (slice a u j).len = a := by
  have n : 0 < a/u := Nat.div_pos ha hu
  let last : Fin (a/u) := ⟨a/u-1,by omega⟩
  have eq (j : Fin (a/u)) : j.val+1 = a/u ↔ j = last := by
    rw [Fin.ext_iff];unfold last;dsimp;omega
  simp only [slice,eq,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    sum_ite_eq',mem_univ,↓reduceIte]
  rw [Nat.mul_comm];exact Nat.div_add_mod a u

end Seg

abbrev Chains (n : ℕ) := Partition (univ : Cube n)

namespace Chains
variable {n h H d u : ℕ} (D : Chains n)

abbrev Segments (H u : ℕ) := Σ i : D.I, Fin ((D.len i-3*H)/u)

def seg (H u : ℕ) (j : D.Segments H u) := Seg.slice (D.len j.1 - 3*H) u j.2

def view (i : D.Segments H u) (k : Fin H) (x : ℕ) := D.z i.1 (x+3*k.val)

theorem inside (i : D.Segments H u) (k : Fin H) {x : ℕ} (hx : x ∈ (D.seg H u i).pts) :
    x + 3*k.val < D.len i.1 := by
  have z : x < D.len i.1 - 3*H := Seg.slice_lt hx
  omega

theorem unique_view (k : Fin H) {i j : D.Segments H u} {x y : ℕ}
    (hx : x ∈ (D.seg H u i).pts) (hy : y ∈ (D.seg H u j).pts)
    (eq : D.view i k x = D.view j k y) : i = j ∧ x = y := by
  obtain ⟨l,p⟩ := D.unique _ _ _ _ (D.inside i k hx) (D.inside j k hy) eq
  have e : x = y := by omega
  subst y
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,c⟩
  change i = j at l
  subst j
  exact ⟨congrArg (Sigma.mk i) (Seg.slice_unique hx hy),rfl⟩

def next (Y Z : Cube n) :=
  ∃ i x y, x < D.len i ∧ y < D.len i ∧ x ≤ y+1 ∧ y ≤ x+1 ∧ D.z i x = Y ∧ D.z i y = Z

theorem self_next (Y : Cube n) : D.next Y Y := by
  obtain ⟨i,x,h,e⟩ := D.cover Y (subset_univ _)
  exact ⟨i,x,x,h,h,by omega,by omega,e,e⟩

theorem neighbor (i : D.Segments H u) (k : Fin H) {x y : ℕ}
    (hx : x ∈ (D.seg H u i).pts) (hy : y ∈ (D.seg H u i).pts) (l : x ≤ y+1) (r : y ≤ x+1) :
    D.next (D.view i k x) (D.view i k y) :=
  ⟨i.1,_,_,D.inside i k hx,D.inside i k hy,by omega,by omega,rfl,rfl⟩

theorem climb (i : D.Segments H u) {x : ℕ} (hx : x ∈ (D.seg H u i).pts) (k l : Fin H)
    (kl : k < l) {Y Z : Cube n} (a : D.next (D.view i k x) Y) (b : D.next (D.view i l x) Z) :
    Y ⊆ Z := by
  obtain ⟨i',x',y,hx',hy,_,a,e,rfl⟩ := a
  obtain ⟨j,x'',z,hx'',hz,b,_,f,rfl⟩ := b
  obtain ⟨rfl,rfl⟩ := D.unique _ _ _ _ (D.inside i k hx) hx' e.symm
  obtain ⟨rfl,rfl⟩ := D.unique _ _ _ _ (D.inside i l hx) hx'' f.symm
  exact D.mono _ _ _ (by omega) hz

def chart (h H d : ℕ) (hh : 1 ≤ h) : Charts (n+n) H h d where
  J := D.Segments H (2^d * Box.base h) × D.Segments H (2^d * Box.base h)
  D j := ⟨D.seg _ _ j.1,D.seg _ _ j.2⟩
  fits j := by
    have p : 0 < Box.base h := lt_of_lt_of_le (by decide) (Box.base_lower hh).1
    exact ⟨Seg.slice_len (by positivity) _,Seg.slice_len (by positivity) _⟩
  center j k x := combine n n (D.view j.1 k x.1,D.view j.2 k x.2)
  close Y Z := D.next ((combine n n).symm Y).1 ((combine n n).symm Z).1 ∧
    D.next ((combine n n).symm Y).2 ((combine n n).symm Z).2
  refl y := ⟨D.self_next _,D.self_next _⟩
  near := by
    intro j k z hz w hw a b c e
    simp only [Equiv.symm_apply_apply]
    exact ⟨D.neighbor _ _ (mem_product.mp hz).1 (mem_product.mp hw).1 a b,
      D.neighbor _ _ (mem_product.mp hz).2 (mem_product.mp hw).2 c e⟩
  inj := by
    intro k j z hz i w hw e
    obtain ⟨a,b⟩ := Prod.mk.inj ((combine n n).injective e)
    obtain ⟨c,e⟩ := D.unique_view k (mem_product.mp hz).1 (mem_product.mp hw).1 a
    obtain ⟨f,g⟩ := D.unique_view k (mem_product.mp hz).2 (mem_product.mp hw).2 b
    exact ⟨Prod.ext c f,Prod.ext e g⟩
  rise := by
    intro j z hz k l kl y w a b
    simp only [Equiv.symm_apply_apply] at a b
    have s := D.climb _ (mem_product.mp hz).1 k l kl a.1 b.1
    have t := D.climb _ (mem_product.mp hz).2 k l kl a.2 b.2
    simpa only [Equiv.apply_symm_apply] using (combine_le ((combine n n).symm y)
      ((combine n n).symm w)).mpr ⟨s,t⟩

def length (H u : ℕ) := ∑ i, (D.seg H u i).len

theorem chart_area (hh : 1 ≤ h) (H d : ℕ) :
    (D.chart h H d hh).area = (D.length H (2^d * Box.base h):ℝ)^2 := by
  let u := 2^d * Box.base h
  change ∑ j : D.Segments H u × D.Segments H u, (Box.mk (D.seg H u j.1) (D.seg H u j.2)).area = _
  rw [Fintype.sum_prod_type,length,Nat.cast_sum,sq,sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Box.area,Box.pts,card_product,Nat.cast_mul,Seg.card,Seg.card]

end Chains
end
end HeightRounding
