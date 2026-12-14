import ProbSample

/-! Edge supports and counting. Tests may cross arbitrarily many blocks. -/
namespace TestRounding
open Finset
open scoped Classical
noncomputable section

variable {E R Z T : Type} [Fintype E] [Fintype T] {p : Scale}

def mass (a c : E → ℝ) := ∑ e, a e * c e

def support (a : E → ℝ) := univ.filter fun e => a e ≠ 0

def loads (s : Finset E) (src : E → R) (i : R) := s.filter fun e => src e = i

def Size (s : Finset E) (src : E → R) (n : ℕ) := ∀ i, (loads s src i).card ≤ n

omit [Fintype E] in
theorem Size.refine {s : Finset E} {src : E → R} {n : ℕ} (h : Size s src n)
    {dst : E → Z} (g : Z → R) (hg : ∀ e ∈ s, g (dst e) = src e) : Size s dst n := by
  intro i
  refine (card_le_card ?_).trans (h (g i))
  intro e he
  obtain ⟨he,h'⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he,(hg e he).symm.trans (congrArg g h')⟩

structure Graph (p : Scale) (E T : Type) [Fintype E] [Fintype T] where
  x : E → ℝ
  c : T → E → ℝ
  nonneg : ∀ e, 0 ≤ x e
  cap : ∀ e, x e ≤ 1 / p.D
  coeff : ∀ t e, 0 ≤ c t e ∧ c t e ≤ 1 / p.D
  floor : ∀ t e, c t e ≠ 0 → 1 / (p.n:ℝ) ≤ x e * c t e
  spread : ∀ e, (univ.filter (fun t => c t e ≠ 0)).card ≤ p.n
  total : ∀ t, mass x (c t) ≤ 1

namespace Graph
variable (A : Graph p E T)

def edges := support A.x
def μ (t : T) := mass A.x (A.c t)

theorem count (t : T) : (support (A.c t)).card ≤ p.n := by
  have hn : 0 < (p.n:ℝ) := Nat.cast_pos.mpr p.hn
  have b : (support (A.c t)).card * (1 / (p.n:ℝ)) ≤ 1 := calc
    _ = ∑ _e ∈ support (A.c t), 1 / (p.n:ℝ) := by simp
    _ ≤ ∑ e ∈ support (A.c t), A.x e * A.c t e :=
      sum_le_sum fun e he => A.floor _ _ (mem_filter.mp he).2
    _ ≤ mass A.x (A.c t) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun e _ _ => mul_nonneg (A.nonneg e) (A.coeff t e).1
    _ ≤ 1 := A.total t
  rw [←mul_div_assoc,mul_one,div_le_iff₀ hn,one_mul] at b
  exact_mod_cast b

theorem valid (t : T) (e : E) (h : e ∈ support (A.c t)) : e ∈ A.edges := by
  have z := A.floor t e (mem_filter.mp h).2
  have hn : 0 < (p.n:ℝ) := Nat.cast_pos.mpr p.hn
  refine mem_filter.mpr ⟨mem_univ _,fun k => ?_⟩
  rw [k,zero_mul] at z
  exact (not_le.mpr (by positivity)) z

def tests : Sparse p.n E T where
  edges := A.edges
  foot t := support (A.c t)
  hit e := univ.filter fun t => A.c t e ≠ 0
  count := A.count
  spread e := (A.spread e).trans (Nat.le_add_right _ _)
  valid := A.valid
  incident _ _ h := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩

/-- Extend the tests by degree queries, with at most two new incidences per edge. -/
def extend (f : Z → Finset E) (v : E → Finset Z)
    (hf : ∀ z, (f z).card ≤ p.n) (hv : ∀ e, (v e).card ≤ 2)
    (hs : ∀ z e, e ∈ f z → e ∈ A.edges ∧ z ∈ v e) : Sparse p.n E (Z ⊕ T) where
  edges := A.edges
  foot := Sum.elim f (fun t => support (A.c t))
  hit e := (v e).image Sum.inl ∪ (A.tests.hit e).image Sum.inr
  count := by rintro (z|t); exact hf z; exact A.count t
  spread e := by
    apply (card_union_le _ _).trans
    rw [Nat.add_comm p.n]
    exact Nat.add_le_add (card_image_le.trans (hv e)) (card_image_le.trans (A.spread e))
  valid := by rintro (z|t) e h; exact (hs z e h).1; exact A.valid t e h
  incident := by
    rintro (z|t) e h
    · exact mem_union_left _ (mem_image_of_mem _ (hs z e h).2)
    · exact mem_union_right _ (mem_image_of_mem _ (A.tests.incident t e h))

def side (tgt : E → Z) (h : Size A.edges tgt p.n) : Sparse p.n E (Z ⊕ T) :=
  A.extend (loads A.edges tgt) (fun e => {tgt e}) h (by simp) (by
    intro z e he
    obtain ⟨h,k⟩ := mem_filter.mp he
    exact ⟨h,mem_singleton.mpr k.symm⟩)

theorem not_foot (t : T) (e : E) (h : e ∉ support (A.c t)) : A.c t e = 0 := by
  by_contra k
  exact h (mem_filter.mpr ⟨mem_univ _,k⟩)
end Graph

def keep (tgt : E → Z) (z : Z) (a : E → ℝ) (e : E) :=
  if tgt e = z then a e else 0

@[simp] theorem sum_keep (tgt : E → Z) (z : Z) (a : E → ℝ) :
    ∑ e, keep tgt z a e = pile tgt z a := by rw [pile,sum_filter]; rfl

theorem pile_id (e : E) (f : E → ℝ) : pile id e f = f e := by
  simp [pile,sum_filter]

theorem thin_pile (src : E → R) (tgt : E → Z) (hs : ∀ a b, src a = src b → tgt a = tgt b → a = b)
    (a : E → ℝ) (ha : ∀ e, a e ≤ 1) (i : R) (z : Z) :
    pile src i (keep tgt z a) ≤ 1 := by
  by_cases h : ∃ e, src e = i ∧ tgt e = z
  · obtain ⟨e,hi,hz⟩ := h
    unfold pile
    rw [sum_eq_single e,keep,if_pos hz]
    · exact ha e
    · intro u hu hne
      rw [keep, if_neg (fun h => hne (hs _ _ ((mem_filter.mp hu).2.trans hi.symm)
        (h.trans hz.symm)))]
    · exact fun h => False.elim (h (mem_filter.mpr ⟨mem_univ e,hi⟩))
  · have z : pile src i (keep tgt z a) = 0 := by
      apply sum_eq_zero
      intro e he
      exact if_neg (fun k => h ⟨e,(mem_filter.mp he).2,k⟩)
    rw [z]
    exact zero_le_one

theorem pile_mass (src : E → R) (i : R) (a c : E → ℝ)
    (ha : ∀ e, 0 ≤ a e) (hc : ∀ e, c e ≤ 1 / p.D) :
    pile src i (fun e => a e * c e) ≤ pile src i a / p.D := by
  have h : pile src i (fun e => a e * (1 / p.D)) = pile src i a / p.D := by
    unfold pile
    rw [←sum_mul,←mul_div_assoc,mul_one]
  rw [←h]
  exact pile_le fun e _ => mul_le_mul_of_nonneg_left (hc e) (ha e)

end
end TestRounding
