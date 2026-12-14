import LongFamily

/-!
# From a weak embedding to the rank obstruction
GPT、甄喜亮、胡涵

First delete the common coordinates of the upper cone at u. The old
poset embeds in this cone even though it has fewer comparisons.
-/
namespace LongChains
open Finset Blocks BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {a k M D r N l t : ℕ} {base : Bool}

theorem stem_bits {g : V a k M D base → Cube r}
    (hg : OnSkeleton (outside a k M D base) g) : a ≤ (g .u).card := by
  have strict (x y : V a k M D base) (hx : x ∉ outside a k M D base)
      (hy : y ∉ outside a k M D base) (le : precedes x y) (ne : x ≠ y) :
      (g x).card < (g y).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hg.2 hx hy le,fun e => ne (hg.1 hx hy e)⟩)
  let f : Fin a → Fin (g .u).card := fun i =>
    ⟨(g (.stem i)).card,strict (.stem i) .u (by simp) (by simp) trivial (by simp)⟩
  have mono : StrictMono f := by
    intro i j hij
    exact strict (.stem i) (.stem j) (by simp) (by simp) hij.le (by simp [hij.ne])
  simpa using Fintype.card_le_of_injective f mono.injective

theorem length_lower {g : P a k M D → Cube r}
    (hg : OnSkeleton (outside a k M D true) g) : a+2 ≤ r := by
  have strict (x y : P a k M D) (hx : x ∉ outside a k M D true)
      (hy : y ∉ outside a k M D true) (le : precedes x y) (ne : x ≠ y) :
      (g x).card < (g y).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hg.2 hx hy le,fun e => ne (hg.1 hx hy e)⟩)
  have a0 := stem_bits hg
  have a1 := strict .u .p (by simp) (by simp) rfl (by simp)
  have a2 := strict .p .q (by simp) (by simp) trivial (by simp)
  have a3 : (g .q).card ≤ r := by simpa using card_le_univ (g .q)
  omega

def old (a D : ℕ) : Original k M → P a k M D
  | .u => .u
  | .v => .v
  | .p => .p
  | .q => .q
  | .row i => .row i
  | .stem i | .dot i => Fin.elim0 i

theorem old_mono (a D : ℕ) : Monotone (old (k:=k) (M:=M) a D) := by
  intro x y h
  change precedes _ _ at h ⊢
  cases x <;> cases y <;> simp [precedes,old] at * <;>
    first | assumption | contradiction | exact Fin.elim0 (by assumption)

theorem old_inj (a D : ℕ) : Function.Injective (old (k:=k) (M:=M) a D) := by
  intro x y h
  cases x <;> cases y <;> simp [old] at * <;>
    first | assumption | exact Fin.elim0 (by assumption)

theorem old_above (a D : ℕ) (x : Original k M) : .u ≤ old a D x := by
  change precedes _ _
  cases x <;> simp [old,precedes] <;> exact Fin.elim0 (by assumption)

/-- The deletion in §4.1 leaves a genuine weak embedding of the original
    two-chain skeleton with all its outer rows. -/
theorem delete_common (h : Admits (P a k M D) (a+t)) :
    Admits (Original k M) t := by
  obtain ⟨f,hf⟩ := h
  have hg : OnSkeleton (outside a k M D true) f :=
    ⟨fun _ _ _ _ e => hf.1 e,fun _ _ _ _ e => hf.2 e⟩
  obtain ⟨e,he⟩ := common_split (f .u) (stem_bits hg) (t:=t) rfl
  let F := fun x : Original k M => BooleanExtensions.split e (f (old a D x))
  have left (x) : (F x).1 = univ := he _ (hf.2 (old_above _ _ _))
  refine ⟨fun x => (F x).2,?_,?_⟩
  · intro x y hxy
    apply old_inj a D
    apply hf.1
    apply (BooleanExtensions.split e).injective
    exact Prod.ext ((left x).trans (left y).symm) hxy
  · intro x y hxy
    exact ((split_le e _ _).mp (hf.2 (old_mono _ _ hxy))).2

/-- Turn the labels of the actual poset into the data for the two rank cuts. -/
def toFamily (f : V a k M D base → Cube (N+1)) (hf : Weak f) :
    RankCut.Family N k M := by
  have lt (x y) (h : precedes x y) (ne : x ≠ y) : f x ⊂ f y :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hf.2 h,fun e => ne (hf.1 e)⟩
  refine {
    p := f .p, q := f .q, r := f .u, s := f .v
    chain := fun i => f (.row i)
    inject := fun _ _ e => V.row.inj (hf.1 e)
    mono := fun i j z h => lt _ _ ⟨rfl,h.le⟩ (by simp [h.ne])
    pq := lt _ _ trivial (by simp)
    rs := lt _ _ trivial (by simp)
    lower := fun _ _ h => lt _ _ h (by simp)
    upper := fun _ _ h => lt _ _ h (by simp)
    xr := fun _ _ _ e => by cases hf.1 e
    yq := fun _ _ _ e => by cases hf.1 e }

theorem family_of_admits (h : Admits (P a k M D) (a+(N+1))) :
    Nonempty (RankCut.Family N k M) := by
  obtain ⟨f,hf⟩ := delete_common h
  exact ⟨toFamily f hf⟩

theorem rank_necessary (h : Admits (P a k M D) (a+(N+1)))
    (kt : t < k) (fits : l+(k+t-1) ≤ N+1) :
    (k-t)*M + RankCut.band N l (l+(k+t-1)) ≤ 2^N := by
  obtain ⟨f⟩ := family_of_admits h
  exact f.any_band kt fits

theorem rank_impossible (a D : ℕ) (hk : 0 < k) (fits : l+(k-1) ≤ N+1)
    (big : 2^N < k*M + RankCut.band N l (l+(k-1))) :
    ¬ Admits (P a k M D) (a+(N+1)) := by
  intro h
  have b := rank_necessary (t:=0) (l:=l) h hk fits
  simp only [Nat.sub_zero,Nat.add_zero] at b
  exact (not_le_of_gt big) b

#print axioms delete_common
#print axioms toFamily
#print axioms rank_impossible
end
end LongChains
