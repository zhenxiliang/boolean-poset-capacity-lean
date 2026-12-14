import Dimension
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Oriented paths and complete layered orders

A cut after level i is the union of all labels up to i. If this cut
is a label at level i, the edge must be charged to level i+1.
Otherwise we charge i. This also handles constant columns jumping at a cut.
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {h n : ℕ} {a : Fin h → ℕ}

structure K (a : Fin h → ℕ) where
  level : Fin h
  key : Fin (a level)

def levels (a : Fin h → ℕ) : K a ≃ Σ i, Fin (a i) :=
  ⟨fun x => ⟨x.level,x.key⟩, fun x => ⟨x.1,x.2⟩,fun _ => rfl,fun _ => rfl⟩

instance : Fintype (K a) := Fintype.ofEquiv _ (levels a).symm
@[simp] theorem card_K (a : Fin h → ℕ) : Fintype.card (K a) = ∑ i, a i := by
  simp [Fintype.card_congr (levels a),Fintype.card_sigma]

instance : PartialOrder (K a) where
  le x y := x = y ∨ x.level < y.level
  le_refl _ := .inl rfl
  le_trans x y z hx hy := by
    rcases hx with rfl|hx
    · exact hy
    rcases hy with rfl|hy
    · exact .inr hx
    exact .inr (hx.trans hy)
  le_antisymm x y hx hy := by
    rcases hx with h|h
    · exact h
    exact (hy.resolve_right (not_lt_of_ge h.le)).symm

@[simp] theorem K_lt {x y : K a} : x < y ↔ x.level < y.level := by
  rw [lt_iff_le_not_le]
  change (_ = _ ∨ _) ∧ ¬(_ = _ ∨ _) ↔ _
  constructor
  · rintro ⟨rfl|l,q⟩
    · exact (q (.inl rfl)).elim
    exact l
  · intro l
    refine ⟨.inr l, ?_⟩
    rintro (rfl|z)
    · exact l.false
    exact (l.trans z).false

/-- Only edges i with i+1 < h are read. True means pointing to i+1. -/
abbrev Orientation := ℕ → Prop
def L (o : Orientation) (i : Fin h) := 0 < i.val ∧ o (i.val-1)
def R (o : Orientation) (i : Fin h) := i.val+1 < h ∧ ¬ o i.val
def indeg (o : Orientation) (i : Fin h) : ℕ :=
  (if L o i then 1 else 0) + (if R o i then 1 else 0)
def width (a : Fin h → ℕ) (o : Orientation) (i : Fin h) :=
  Nat.clog 2 (a i + indeg o i)
def cost (a : Fin h → ℕ) (o : Orientation) := ∑ i, width a o i
theorem pathExists (a : Fin h → ℕ) : ∃ d, ∃ o, cost a o = d :=
  ⟨_,fun _ => True,rfl⟩
def D (a : Fin h → ℕ) := Nat.find (pathExists a)
theorem D_spec (a : Fin h → ℕ) : ∃ o, cost a o = D a := Nat.find_spec (pathExists a)
theorem D_le (a : Fin h → ℕ) (o : Orientation) : D a ≤ cost a o :=
  Nat.find_min' (pathExists a) ⟨o,rfl⟩

def window (A B : Cube n) := univ.filter fun X => A ⊆ X ∧ X ⊆ B
theorem card_window {A B : Cube n} (hA : A ⊆ B) :
    (window A B).card = 2^(B.card-A.card) := by
  have c : (B \ A).card = B.card - A.card := by
    have := card_sdiff_add_card_eq_card hA
    omega
  rw [← c,← card_powerset]
  apply card_bij (fun X _ => X \ A)
  · intro X hX
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_filter.mp hX).2.2 Subset.rfl)
  · intro X hX Y hY he
    rw [← union_sdiff_of_subset (mem_filter.mp hX).2.1,
      ← union_sdiff_of_subset (mem_filter.mp hY).2.1,he]
  · intro X hX
    have s := mem_powerset.mp hX
    refine ⟨A ∪ X,mem_filter.mpr ⟨mem_univ _,subset_union_left,union_subset hA
      (s.trans sdiff_subset)⟩,?_⟩
    ext i
    have z : i ∈ X → i ∉ A := fun hi => (mem_sdiff.mp (s hi)).2
    simp only [mem_sdiff,mem_union]
    exact ⟨fun q => q.1.resolve_left q.2,fun q => ⟨.inr q,z q⟩⟩

def allowed (A B : Cube n) (l r : Prop) : Finset (Cube n) :=
  let t := if l then (window A B).erase A else window A B
  if r then t.erase B else t

theorem mem_allowed {A B X : Cube n} {l r : Prop} :
    X ∈ allowed A B l r ↔ A ⊆ X ∧ X ⊆ B ∧ (l → X ≠ A) ∧ (r → X ≠ B) := by
  by_cases hl : l <;> by_cases hr : r <;>
    simp [allowed,window,hl,hr,and_assoc,and_left_comm,and_comm]

theorem card_allowed {A B : Cube n} (s : A ⊆ B) (l r : Prop) :
    (allowed A B l r).card = 2^(B.card-A.card) - ((if l then 1 else 0) +
        (if r then 1 else 0)) := by
  have ma : A ∈ window A B := by simp [window,s]
  have mb : B ∈ window A B := by simp [window,s]
  by_cases hl : l <;> by_cases hr : r <;>
    simp only [allowed,hl,hr,if_true,if_false,card_erase_of_mem ma,card_erase_of_mem mb,
      card_window s]
  · by_cases he : B = A
    · subst B
      simp [card_erase_of_mem ma,card_window Subset.rfl]
    rw [card_erase_of_mem (mem_erase.mpr ⟨he,mb⟩),card_erase_of_mem ma,card_window s]
    omega
  all_goals simp


def pref (w : Fin h → ℕ) (j : ℕ) := ∑ i, if i.val < j then w i else 0

theorem pref_next (w : Fin h → ℕ) (i : Fin h) :
    pref w (i.val+1) = pref w i.val + w i := by
  have eq : (∑ j : Fin h, if i = j then w i else 0) = w i := by simp
  unfold pref
  conv_rhs => rhs; rw [← eq]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases he : i = j
  · subst j; simp
  have ne : i.val ≠ j.val := fun e => he (Fin.ext e)
  simp only [if_neg he,add_zero]
  split <;> split <;> omega

def first (n k : ℕ) : Cube n := univ.filter (fun x => x.val < k)
theorem card_first {k : ℕ} (le : k ≤ n) : (first n k).card = k := by
  conv_rhs => rw [← card_fin k]
  apply card_bij (fun x hx => (⟨x.val,(mem_filter.mp hx).2⟩ : Fin k))
  · exact fun _ _ => mem_univ _
  · intro x hx y hy e; exact Fin.ext (congrArg (@Fin.val k) e)
  · exact fun x _ => ⟨⟨x.val,x.isLt.trans_le le⟩,mem_filter.mpr ⟨mem_univ _,x.isLt⟩,rfl⟩

theorem cuts_exist (w : Fin h → ℕ) :
    ∃ C : ℕ → Cube (∑ i, w i), Monotone C ∧
      ∀ i : Fin h, (C (i.val+1)).card - (C i.val).card = w i := by
  have b (j : ℕ) : pref w j ≤ ∑ i, w i := by
    apply sum_le_sum
    intro i _; split <;> omega
  refine ⟨fun j => first _ (pref w j),?_,?_⟩
  · intro j k hj i hi
    refine mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 ?_⟩
    apply sum_le_sum
    intro i _; split <;> split <;> omega
  · intro i
    rw [card_first (b _),card_first (b _),pref_next,Nat.add_sub_cancel_left]

theorem orient_upper (pos : ∀ i, 0 < a i) (o : Orientation) :
    Admits (K a) (cost a o) := by
  obtain ⟨C,hC,c⟩ := cuts_exist (width a o)
  let T (i : Fin h) := allowed (C i.val) (C (i.val+1)) (L o i) (R o i)
  have select (i : Fin h) : Nonempty (Fin (a i) ↪ T i) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,Fintype.card_coe]; unfold T; rw [card_allowed (hC (Nat.le_succ _)),c i]
    exact Nat.le_sub_of_add_le (Nat.le_pow_clog (by decide : 1 < 2) (a i + indeg o i))
  let g := fun i => Classical.choice (select i)
  let f : K a → Cube (cost a o) := fun x => (g x.level x.key).val
  have mem (x : K a) := mem_allowed.mp (show f x ∈ T x.level from (g _ _).property)
  have mono {x y : K a} (lt : x.level < y.level) : f x ⊆ f y :=
    (mem x).2.1.trans ((hC (Fin.lt_def.mp lt)).trans (mem y).1)
  have adj {x y : K a} (le : x.level.val+1 = y.level.val) : f x ≠ f y := by
    intro e
    have t : f x = C (x.level.val+1) := Subset.antisymm (mem x).2.1
      (by rw [e,le]; exact (mem y).1)
    by_cases ho : o x.level.val
    · exact (mem y).2.2.1 ⟨by omega,by rwa [←le,Nat.add_sub_cancel]⟩
        (by rw [←le,←e,t])
    exact (mem x).2.2.2 ⟨by omega,ho⟩ t
  have ne {x y : K a} (lt : x.level < y.level) : f x ≠ f y := by
    let i : Fin h := ⟨x.level.val+1,by omega⟩
    by_cases he : i = y.level
    · exact adj (congrArg Fin.val he)
    let z : K a := ⟨i,⟨0,pos i⟩⟩
    have l : x.level < z.level := Nat.lt_succ_self _
    have u : z.level < y.level := by change i < _; exact lt_of_le_of_ne (show i ≤ y.level from Fin.lt_def.mp lt) he
    intro e
    exact adj (x := x) (y := z) rfl (Subset.antisymm (mono l)
      (by rw [e]; exact mono u))
  refine ⟨f,?_,?_⟩
  · rintro ⟨i,k⟩ ⟨j,l⟩ e
    rcases lt_trichotomy i j with t|rfl|t
    · exact (ne t e).elim
    · have : k = l := (g i).injective (Subtype.ext e)
      rw [this]
    exact (ne t e.symm).elim
  · intro x y le
    rcases (le : x = y ∨ x.level < y.level) with rfl|t
    · exact Subset.rfl
    exact mono t


theorem telescope (C : ℕ → Cube n) (mono : Monotone C) (h : ℕ) :
    ∑ i : Fin h, ((C (i.val+1)).card - (C i.val).card) ≤ n := by
  have aux (k : ℕ) : ∑ i ∈ range k, ((C (i+1)).card - (C i).card) ≤ (C k).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have l := card_le_card (mono (show k ≤ k+1 from Nat.le_succ k))
      omega
  rw [Fin.sum_univ_eq_sum_range (fun j => (C (j+1)).card - (C j).card)]
  exact (aux h).trans (by simpa using (card_le_univ (C h)))

theorem orient_lower (pos : ∀ i, 0 < a i) {f : K a → Cube n} (hf : Weak f) :
    D a ≤ n := by
  let C (k : ℕ) := (univ.filter (fun x : K a => x.level.val < k)).biUnion f
  have hc : Monotone C := by
    intro k l hkl i hi
    obtain ⟨x,hx,hi⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans_le hkl⟩,hi⟩
  let o : Orientation := fun i => ∃ x, x.level.val = i ∧ f x = C (i+1)
  refine (D_le a o).trans (le_trans ?_ (telescope C hc h))
  apply sum_le_sum
  intro i _
  rw [width,← Nat.le_pow_iff_clog_le (by decide : 1 < 2)]
  let T := allowed (C i.val) (C (i.val+1)) (L o i) (R o i)
  have enter (k : Fin (a i)) : f ⟨i,k⟩ ∈ T := by
    apply mem_allowed.mpr
    refine ⟨?_,?_,?_,?_⟩
    · intro b hb
      obtain ⟨y,hy,hb⟩ := mem_biUnion.mp hb
      exact hf.2 (.inr (mem_filter.mp hy).2) hb
    · intro b hb
      exact mem_biUnion.mpr ⟨⟨i,k⟩,mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_self _⟩,hb⟩
    · rintro ⟨p,x,ex,ef⟩ e
      have eq := hf.1 (ef.trans (by rw [Nat.sub_add_cancel p,e]))
      have eq' : x.level = i := congrArg K.level eq
      omega
    · exact fun r e => r.2 ⟨⟨i,k⟩,rfl,e⟩
  have b := Fintype.card_le_of_injective (fun k => (⟨f ⟨i,k⟩,enter k⟩ : T))
    (by
      intro k l eq
      have e := hf.1 (congrArg (fun x : T => x.val) eq)
      simpa using e)
  rw [Fintype.card_fin,Fintype.card_coe] at b
  unfold T at b
  rw [card_allowed (hc (show i.val ≤ i.val+1 from Nat.le_succ _))] at b
  have p := pos i
  unfold indeg
  omega

/-- Alternative manuscript, Lemma 2, including the empty path. -/
theorem dim_K (pos : ∀ i, 0 < a i) : dim (K a) = D a := by
  obtain ⟨o,e⟩ := D_spec a
  obtain ⟨f,hf⟩ := dim_spec (P := K a)
  exact le_antisymm ((dim_le (orient_upper pos o)).trans_eq e) (orient_lower pos hf)

#print axioms dim_K
end
end OrdRanks
