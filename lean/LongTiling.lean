import LongProduct

/-! Turn each aligned rectangle into disjoint suffix chains and add up
the rounding loss over the whole cube. -/
namespace LongChains
open Finset BooleanExtensions SymmetricChains
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {a b k N : ℕ}

structure Tiling (N : ℕ) where
  I : Type
  [finiteIndex : Fintype I]
  len : I → ℕ
  z : I → ℕ → Cube N
  mono : ∀ i t u, t ≤ u → u < len i → z i t ⊆ z i u
  unique : ∀ i j t u, t < len i → u < len j → z i t = z j u → i = j ∧ t = u

attribute [instance] Tiling.finiteIndex

variable (D : Chains a) (F : Chains b) (hk : 0 < k)

def rotation (p : D.I × F.I) :=
  Rectangle.aligned (wide D F p) (thin D F p) hk

def lineLength (x : Lines D F) :=
  Rectangle.length (rotation D F hk x.1) (wide D F x.1) x.2

def position (x : Lines D F) (t : ℕ) :=
  turn (D.len x.1.1) (F.len x.1.2)
    (Rectangle.point (rotation D F hk x.1) (wide D F x.1) x.2 t)

theorem fits (x : Lines D F) (t : ℕ) (ht : t < lineLength D F hk x) :
    (position D F hk x t).1 < D.len x.1.1 ∧ (position D F hk x t).2 < F.len x.1.2 := by
  have ab : thin D F x.1 ≤ wide D F x.1 := min_le_max
  obtain ⟨l,u,_⟩ := Rectangle.valid (rotation D F hk x.1) ab x.2 t ht
  exact turn_valid l u

def tiling : Tiling (a+b) where
  I := Lines D F
  len := lineLength D F hk
  z x t := cell D F x.1 (position D F hk x t)
  mono x t u tu hu := by
    obtain ⟨l,r⟩ := fits D F hk x u hu
    obtain ⟨l',r'⟩ := Rectangle.mono (rotation D F hk x.1) (wide D F x.1) x.2 t u tu
    obtain ⟨x',y'⟩ := turn_mono (D.len x.1.1) (F.len x.1.2) l' r'
    exact join_mono (D.mono _ _ _ x' l) (F.mono _ _ _ y' r)
  unique := by
    rintro ⟨p,j⟩ ⟨q,i⟩ t u ht hu eq
    obtain ⟨rfl,e⟩ := cell_unique D F (fits D F hk _ _ ht) (fits D F hk _ _ hu) eq
    obtain ⟨rfl,rfl⟩ := Rectangle.unique (rotation D F hk p) (min_le_max) j i t u
      ht hu (turn_inj _ _ e)
    exact ⟨rfl,rfl⟩

def Tiling.count (T : Tiling N) (k : ℕ) := ∑ i, slots k (T.len i)

theorem total_slots :
    2^(a+b) ≤ k*(tiling D F hk).count k + (k-1)*width (a+b) +
      (k-1)^2*(width a * width b) := by
  have row (p : D.I × F.I) :
      wide D F p * thin D F p ≤ k*(∑ i, slots k (lineLength D F hk ⟨p,i⟩))
        + (k-1)*thin D F p + (k-1)^2 :=
    Rectangle.slot_bound (min_le_max) hk
  have q := sum_le_sum (s:=univ) fun p _ => row p
  rw [area_count,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,width_count,
    sum_const,smul_eq_mul,card_univ,Fintype.card_prod,D.count,F.count,
    card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,mul_comm _ ((k-1)^2)] at q
  change _ ≤ k*(∑ i : Lines D F, slots k (lineLength D F hk i)) + _ + _
  rw [Fintype.sum_sigma]
  exact q

theorem tiling_exists (a b : ℕ) (hk : 0 < k) :
    ∃ T : Tiling (a+b), 2^(a+b) ≤ k*T.count k + (k-1)*width (a+b) +
      (k-1)^2*(width a * width b) := by
  obtain ⟨D⟩ := exists_partition (univ : Cube a)
  obtain ⟨F⟩ := exists_partition (univ : Cube b)
  exact ⟨tiling D F hk,total_slots D F hk⟩

#print axioms tiling_exists
end
end LongChains
