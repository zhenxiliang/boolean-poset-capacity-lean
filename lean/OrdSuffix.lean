import OrdSpectrum
import Mathlib.Data.Finset.Sum

/-!
# A true Boolean prefix and a binomial rank suffix

The join of two coordinate blocks uses a disjoint sum. Decoding colors
keeps cardinalities, enough for strict increase of the total rank.
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {P Q U : Type} [PartialOrder P] [PartialOrder Q] [PartialOrder U]
variable {m n r k : ℕ}

theorem Into.trans (f : Into P Q) (g : Into Q U) : Into P U := by
  obtain ⟨f,hi,hm⟩ := f
  obtain ⟨g,gi,gm⟩ := g
  exact ⟨g ∘ f,gi.comp hi,gm.comp hm⟩

theorem Into.prod (f : Into P Q) (U : Type) [PartialOrder U] :
    Into (U × P) (U × Q) := by
  obtain ⟨f,hi,hm⟩ := f
  exact ⟨fun x => (x.1,f x.2),fun _ _ e =>
    Prod.ext (congrArg (@Prod.fst U Q) e) (hi (congrArg Prod.snd e)),fun _ _ h => ⟨h.1,hm h.2⟩⟩

theorem cube_into : Into (Cube m) (T m) :=
  feasible_iff.mp (cube_rank (f := id) ⟨Function.injective_id,fun _ _ h => h⟩)

def join (x : Cube r × Cube m) : Cube (r+m) :=
  (x.1.disjSum x.2).map (Fintype.equivOfCardEq
    (α := Fin r ⊕ Fin m) (β := Fin (r+m)) (by simp)).toEmbedding

theorem join_card (x : Cube r × Cube m) : (join x).card = x.1.card + x.2.card := by
  rw [join,card_map,card_disjSum]

theorem join_inj : Function.Injective (@join r m) := by
  intro x y e
  have a := disjSum_inj.mp (map_injective _ e)
  exact Prod.ext a.1 a.2

theorem join_mono : Monotone (@join r m) := fun _ _ h =>
  map_subset_map.mpr (disjSum_mono h.1 h.2)

theorem cube_split (e : r + m = n) : Into (Cube n) (Cube r × Cube m) := by
  let u : Fin r ⊕ Fin m ≃ Fin n := Fintype.equivOfCardEq (by simpa)
  exact ⟨BooleanExtensions.split u,(BooleanExtensions.split u).injective,fun _ _ h =>
    (split_le _ _ _).mp h⟩

def color (i : Fin (m+1)) : Fin (bin m i) ≃ powersetCard i.val (univ : Cube m) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,card_powersetCard,card_fin]; rfl)
def decode (x : T m) : Cube m := (color x.level x.key).val

theorem decode_card (x : T m) : (decode x).card = x.level.val :=
  (mem_powersetCard.mp (color x.level x.key).property).2

theorem decode_inj : Function.Injective (@decode m) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ e
  have h := congrArg Finset.card e
  rw [decode_card,decode_card] at h
  have eq : i = j := Fin.ext h
  subst j
  rw [show k = l from (color i).injective (Subtype.ext e)]

abbrev Target (r m : ℕ) := Cube r × T m
@[simp] theorem card_target (r m : ℕ) : Fintype.card (Target r m) = 2^(r+m) := by
  rw [Fintype.card_prod,card_T,Fintype.card_finset,Fintype.card_fin,pow_add]

theorem merge : Into (Target r m) (T (r+m)) := by
  let f : Target r m → Cube (r+m) := fun x => join (x.1,decode x.2)
  have inj : Function.Injective f := by
    intro x y e
    have eq := join_inj e
    exact Prod.ext (congrArg (@Prod.fst (Cube r) (Cube m)) eq) (decode_inj (congrArg Prod.snd eq))
  have strict : StrictMono (fun x => (f x).card) := by
    intro x y l
    have sub : x.1 ⊆ y.1 := l.le.1
    have sm := card_le_card sub
    have le : x.2.level ≤ y.2.level := by
      rcases l.le.2.eq_or_lt with e|u
      · rw [e]
      exact (K_lt.mp u).le
    have sep (h : y.1.card ≤ x.1.card) (z : y.2.level ≤ x.2.level) : False := by
      apply l.ne
      refine Prod.ext (eq_of_subset_of_card_le sub h) ?_
      exact l.le.2.eq_or_lt.resolve_right (fun u => not_le_of_gt (K_lt.mp u) z)
    simp only [f,join_card,decode_card]
    change x.1.card + x.2.level.val < y.1.card + y.2.level.val
    by_contra ne
    exact sep (by omega) (by omega)
  let t : Target r m → Fin (r+m+1) := fun x => ⟨(f x).card,by
    have a := card_le_univ (f x)
    rw [Fintype.card_fin] at a
    omega⟩
  apply feasible_iff.mp
  refine ⟨t,fun _ _ h => strict h,?_⟩
  intro i
  have inc : (univ.filter (fun x => t x = i)).image f ⊆ powersetCard i.val univ := by
    intro X hX
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
    exact mem_powersetCard.mpr ⟨subset_univ _,congrArg Fin.val (mem_filter.mp hx).2⟩
  have c := card_le_card inc
  rw [card_image_of_injective _ inj,card_powersetCard,card_fin] at c
  exact c

variable [Fintype P]

theorem into_target (m : ℕ) (P : Type) [PartialOrder P] [Fintype P] :
    ∃ r, Into P (Target r m) := by
  obtain ⟨f,hf⟩ := dim_spec (P := P)
  let z : T m := ⟨0,⟨0,bin_pos m 0⟩⟩
  exact ⟨dim P,fun x => (f x,z),fun _ _ e => hf.1 (congrArg Prod.fst e),
    fun _ _ h => ⟨hf.2 h,le_rfl⟩⟩

def pre (P : Type) [PartialOrder P] [Fintype P] (m : ℕ) := Nat.find (into_target m P)
theorem pre_spec (P : Type) [PartialOrder P] [Fintype P] (m : ℕ) :
    Into P (Target (pre P m) m) := Nat.find_spec (into_target m P)
theorem pre_le (f : Into P (Target r m)) : pre P m ≤ r :=
  Nat.find_min' (into_target m P) f

theorem rho_pre (P : Type) [PartialOrder P] [Fintype P] (m : ℕ) :
    rho P ≤ pre P m + m :=
  rho_le (feasible_iff.mpr ((pre_spec P m).trans merge))

theorem pre_zero : pre P m = 0 ↔ rho P ≤ m := by
  constructor
  · intro e; have := rho_pre P m; omega
  intro e
  obtain ⟨f,hi,hm⟩ := feasible_iff.mp (rho_iff.mp e)
  exact Nat.eq_zero_of_le_zero (pre_le ⟨fun x => (∅,f x),fun _ _ h => hi (congrArg Prod.snd h),
    fun _ _ h => ⟨le_rfl,hm h⟩⟩)

theorem pre_lower (h : m ≤ dim P) : pre P m + m ≤ dim P := by
  obtain ⟨f,hf⟩ := dim_spec (P := P)
  have g : Into P (Cube (dim P)) := ⟨f,hf⟩
  have z := pre_le ((g.trans (cube_split (show dim P-m+m = dim P from Nat.sub_add_cancel h))).trans
    (cube_into.prod _))
  omega

theorem join_bound [Fintype Q] (f : Into P (Cube r × Q)) : dim P ≤ r + dim Q := by
  obtain ⟨g,hg⟩ := dim_spec (P := Q)
  have k : Into Q (Cube (dim Q)) := ⟨g,hg⟩
  obtain ⟨u,i,l⟩ := (f.trans (k.prod _)).trans (show Into (Cube r × Cube (dim Q))
      (Cube (r+dim Q)) from ⟨join,join_inj,join_mono⟩)
  exact dim_le ⟨u,i,l⟩

theorem pre_upper (P : Type) [PartialOrder P] [Fintype P] (m : ℕ) :
    dim P ≤ pre P m + D (bin m) := (join_bound (pre_spec P m)).trans_eq
      (congrArg (pre P m + ·) (dim_K (bin_pos m)))

/-- The three inequalities in (8), with their separate hypotheses above. -/
theorem suffix_bounds (s : m ≤ rho P) : rho P ≤ pre P m + m ∧ pre P m + m ≤ dim P ∧
    dim P ≤ pre P m + D (bin m) :=
  ⟨rho_pre P m,pre_lower (s.trans (rho_le_dim P)),pre_upper P m⟩

theorem pre_step (s : m < rho P) : pre P (m+1) + 1 ≤ pre P m := by
  have := rho_pre P m
  let r := pre P m - 1
  obtain ⟨f,fi,fm⟩ := pre_spec P m
  obtain ⟨u,ui,um⟩ := cube_split (show r+1 = pre P m by unfold r; omega)
  obtain ⟨v,vi,vm⟩ := (show Into (Target 1 m) (T (m+1)) by
    exact (congrArg (fun j => Into (Target 1 m) (T j)) (Nat.add_comm 1 m)).mp merge)
  let g : P → Target r (m+1) := fun x =>
    ((u (f x).1).1,v ((u (f x).1).2,(f x).2))
  have hg : Into P (Target r (m+1)) := by
    refine ⟨g,?_,fun _ _ h => ⟨(um (fm h).1).1,vm ⟨(um (fm h).1).2,(fm h).2⟩⟩⟩
    intro x y e
    have z := vi (congrArg Prod.snd e)
    have a := congrArg Prod.fst e
    have b := congrArg Prod.fst z
    have c := congrArg Prod.snd z
    exact fi (Prod.ext (ui (Prod.ext a b)) c)
  have := pre_le hg
  unfold r at *
  omega

#print axioms suffix_bounds
#print axioms pre_step
end
end OrdRanks
