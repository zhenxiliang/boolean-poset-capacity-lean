import BlocksLP
import SharpChains

/-!
# Ordered packing in the interior chains

GPT、甄喜亮、胡涵

Start times are one-based. On each prefix run one queue, using a linear
extension to break ties. Delay is at most D. Consecutive prefix ranks are
offset by D. Each suffix chain loses at most (r+1)D slots.
-/
namespace Blocks
open BooleanExtensions Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {X I V : Type} [PartialOrder X] [Fintype X] {r m T D : ℕ}

private theorem priority (t : X → ℕ) :
    ∃ k : X → ℕ, Function.Injective k ∧ (∀ x y, k x ≤ k y → t x ≤ t y) ∧
      ∀ x y, t x = t y → x < y → k x < k y := by
  let N := Fintype.card X
  let d (x : X) := (univ.filter fun y => y ≤ x).card
  let f := Fintype.equivFin X
  let b (x) := t x * (N+1) + d x
  let k (x) := b x * N + (f x).val
  have less (x y) (h : b x < b y) : k x < k y := by
    have z := Nat.mul_le_mul_right N h
    rw [Nat.succ_mul] at z
    have w : (f x).val < N := (f x).isLt
    unfold k
    omega
  have dl (x) : d x ≤ N := card_le_univ _
  refine ⟨k,?_,?_,?_⟩
  · intro x y h
    rcases lt_trichotomy (b x) (b y) with e|e|e
    · exact ((less x y e).ne h).elim
    · unfold k at h
      rw [e] at h
      exact f.injective (Fin.ext (Nat.add_left_cancel h))
    · exact ((less y x e).ne h.symm).elim
  · intro x y h
    by_contra! e
    apply (not_lt_of_ge h) (less y x ?_)
    have z := Nat.mul_le_mul_right (N+1) e
    rw [Nat.succ_mul] at z
    unfold b
    have := dl y
    omega
  · intro x y he h
    apply less
    unfold b
    rw [he]
    apply Nat.add_lt_add_left
    apply card_lt_card
    have sub : (univ.filter fun z => z ≤ x) ⊆ (univ.filter fun z => z ≤ y) :=
      fun _ hz => mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hz).2 h.le⟩
    apply (ssubset_iff_of_subset sub).mpr
    exact ⟨y,by simp,by simp [not_le_of_gt h]⟩

/-- A queue for each prefix. We use a maximum over busy intervals as the
closed form of the greedy earliest-free-slot rule. -/
theorem queue [DecidableEq V] (t : X → ℕ) (v : X → V)
    (ht : ∀ x, 0 < t x ∧ t x ≤ T)
    (cap : ∀ a b, a ≤ b → b ≤ T → ∀ w,
      (univ.filter fun x => v x = w ∧ a < t x ∧ t x ≤ b).card + a ≤ b + D) :
    ∃ q : X → ℕ, (∀ x, t x ≤ q x ∧ q x ≤ t x + D) ∧
      (∀ x y, v x = v y → q x = q y → x = y) ∧
      (∀ x y, v x = v y → t x = t y → x < y → q x < q y) := by
  obtain ⟨k,inj,ord,lt⟩ := priority t
  let S (x : X) (a : ℕ) := univ.filter fun y => v y = v x ∧ a < t y ∧ k y ≤ k x
  let score (x : X) (a : ℕ) := (S x a).card + a
  let q (x : X) := (range (t x)).sup (score x)
  have member (x a) (ha : a < t x) : x ∈ S x a := by simp [S,ha]
  have before (x y) (e : v x = v y) (h : k x < k y) : q x < q y := by
    obtain ⟨a,ha,eq⟩ := exists_mem_eq_sup (range (t x))
      ⟨0,mem_range.mpr (ht x).1⟩ (score x)
    have ay := lt_of_lt_of_le (mem_range.mp ha) (ord x y h.le)
    have sub : S x a ⊆ S y a := by
      intro z hz
      obtain ⟨hz,ea,eb,ec⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,ea.trans e,eb,ec.trans h.le⟩
    have strict : S x a ⊂ S y a := (ssubset_iff_of_subset sub).mpr
      ⟨y,member y a ay,fun h' => (not_le_of_gt h) (mem_filter.mp h').2.2.2⟩
    exact lt_of_lt_of_le (eq.trans_lt (Nat.add_lt_add_right (card_lt_card strict) a))
      (le_sup (f := score y) (mem_range.mpr ay))
  refine ⟨q,?_,?_,fun x y h e l => before x y h (lt x y e l)⟩
  · intro x
    constructor
    · have p : t x - 1 < t x := by have := (ht x).1; omega
      have pos := card_pos.mpr (show (S x (t x - 1)).Nonempty from ⟨x,member x _ p⟩)
      apply le_trans _ (le_sup (f := score x) (mem_range.mpr p))
      unfold score
      omega
    · apply Finset.sup_le
      intro a ha
      refine le_trans (Nat.add_le_add_right (card_le_card ?_) a)
        (cap a _ (mem_range.mp ha).le (ht x).2 (v x))
      intro y hy
      obtain ⟨hy,e,h,k'⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy,e,h,ord y x k'⟩
  · intro x y e h
    rcases lt_trichotomy (k x) (k y) with l|l|l
    · exact ((before x y e l).ne h).elim
    · exact inj l
    · exact ((before y x e.symm l).ne h.symm).elim

omit [PartialOrder X] [Fintype X] in
private theorem reserve (s : Finset X) (len : X → ℕ) (B : ℕ) :
    ∃ off : X → ℕ, ∀ t : ℕ, 0 < t → t ≤ ∑ i ∈ s, (len i - B) →
      ∃ i ∈ s, off i < t ∧ t + B ≤ off i + len i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp; omega⟩
  | @insert i s hi ih =>
    obtain ⟨off,h⟩ := ih
    let u := ∑ j ∈ s, (len j - B)
    refine ⟨fun j => if j = i then u else off j,?_⟩
    intro t pos ht
    rw [sum_insert hi] at ht
    change t ≤ len i - B + u at ht
    by_cases a : t ≤ u
    · obtain ⟨j,hj,e⟩ := h t pos a
      have ne : j ≠ i := fun eq => hi (eq ▸ hj)
      exact ⟨j,mem_insert_of_mem hj,by simpa [ne] using e⟩
    · exact ⟨i,mem_insert_self _ _,by simp only [if_pos]; omega⟩

/-- Realise per-prefix queues on disjoint chains. Equality of suffixes on
different prefixes is permitted. Comparable vertices start at the same time. -/
theorem suffix (t : X → ℕ) (v : X → Cube r) (hv : Monotone v)
    (ht : ∀ x, 0 < t x ∧ t x ≤ T)
    (sync : ∀ x y, x ≤ y → t x = t y)
    (cap : ∀ a b, a ≤ b → b ≤ T → ∀ w,
      (univ.filter fun x => v x = w ∧ a < t x ∧ t x ≤ b).card + a ≤ b + D)
    (hm : 2 ≤ m)
    (space : T + m.choose (m/2) * ((r+1)*D) + 2 ≤ 2^m) :
    ∃ z : X → Cube m, (∀ x, z x ≠ ∅ ∧ z x ≠ univ) ∧ Monotone z ∧
      ∀ x y, v x = v y → z x = z y → x = y := by
  obtain ⟨q,hq,inj,ord⟩ := queue t v ht cap
  obtain ⟨len,s,total,mid,lt,unique,_⟩ := SymmetricChains.interior m hm
  let B := (r+1)*D
  have room : T ≤ ∑ i, (len i - B) := by
    have c := sum_le_sum (s := univ) (fun i _ =>
      (show len i ≤ len i - B + B by omega))
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at c
    unfold B at *
    omega
  obtain ⟨off,h⟩ := reserve univ len B
  have valid (a : {j : ℕ // 0 < j ∧ j ≤ T}) := h a.val a.property.1 (a.property.2.trans room)
  choose chain _ hc using valid
  let i := fun x => chain ⟨t x,ht x⟩
  have ei (x y) (e : t x = t y) : i x = i y := congrArg chain (Subtype.ext e)
  have pre (x) : off (i x) < t x := (hc ⟨t x,ht x⟩).1
  let j (x) := q x + (v x).card * D - (off (i x) + 1)
  have restore (x) : j x + (off (i x) + 1) = q x + (v x).card * D := by
    unfold j
    exact Nat.sub_add_cancel (by have := pre x; have := (hq x).1; omega)
  have range (x) : j x < len (i x) := by
    have up : t x + (r+1)*D ≤ off (i x) + len (i x) := (hc ⟨t x,ht x⟩).2
    rw [Nat.succ_mul] at up
    have vr := Nat.mul_le_mul_right D (show (v x).card ≤ r by simpa using card_le_univ (v x))
    have := (hq x).2
    have := restore x
    omega
  refine ⟨fun x => s (i x) (j x),fun x => mid _ _ (range x),?_,?_⟩
  · intro x y le
    have e := sync x y le
    have ie := ei x y e
    have cmp : q x + (v x).card * D ≤ q y + (v y).card * D := by
      by_cases u : v x = v y
      · rw [u]
        rcases le.eq_or_lt with l|l
        · rw [l]
        · exact Nat.add_le_add_right (ord _ _ u e l).le _
      · have a := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hv le,u⟩)
        have b := Nat.mul_le_mul_right D a
        rw [Nat.succ_mul] at b
        have := (hq x).2
        have := (hq y).1
        omega
    have a := restore x
    rw [ie] at a
    have b := restore y
    have jle : j x ≤ j y := by omega
    dsimp only
    rw [ie]
    rcases jle.eq_or_lt with je|jl
    · rw [je]
    · exact (lt _ _ _ jl (range y)).1
  · intro x y vxy zxy
    obtain ⟨a,b⟩ := unique _ _ _ _ (range x) (range y) zxy
    have c := restore x
    rw [a,b,vxy,restore y] at c
    exact inj x y vxy (Nat.add_right_cancel c.symm)

#print axioms queue
#print axioms suffix

end
end Blocks
