import OrdPath
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Pi

/-!
# Binomial rank capacity and weak embeddings
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {P Q : Type} [Fintype P] [PartialOrder P] [PartialOrder Q]
variable {m h n : ℕ} {a : Fin h → ℕ}

def count (t : P → Fin h) (i : Fin h) := (univ.filter (fun x => t x = i)).card

omit [PartialOrder P] in
theorem count_sum (t : P → Fin h) : ∑ i, count t i = Fintype.card P := by
  unfold count
  rw [sum_card_fiberwise_eq_card_filter]
  simp

def bin (m : ℕ) (i : Fin (m+1)) := m.choose i
theorem bin_pos (m : ℕ) (i : Fin (m+1)) : 0 < bin m i := Nat.choose_pos (by omega)

theorem bin_sum (m : ℕ) : ∑ i, bin m i = 2^m := by
  unfold bin
  rw [Fin.sum_univ_eq_sum_range,Nat.sum_range_choose]

def FitsRanks (t : P → Fin h) (a : Fin h → ℕ) : Prop :=
  StrictMono t ∧ ∀ i, count t i ≤ a i

def Feasible (P : Type) [Fintype P] [PartialOrder P] (m : ℕ) :=
  ∃ t : P → Fin (m+1), FitsRanks t (bin m)

def Into (P Q : Type) [PartialOrder P] [PartialOrder Q] :=
  ∃ f : P → Q, Function.Injective f ∧ Monotone f

theorem into_dim [Fintype Q] (f : Into P Q) : dim P ≤ dim Q := by
  obtain ⟨f,hi,hm⟩ := f
  obtain ⟨g,hg⟩ := dim_spec (P := Q)
  exact dim_le ⟨g ∘ f,hg.1.comp hi,fun _ _ h => hg.2 (hm h)⟩

theorem ranks_iff : (∃ t : P → Fin h, FitsRanks t a) ↔ Into P (K a) := by
  constructor
  · rintro ⟨t,ht,ha⟩
    let F (i : Fin h) := {x : P // t x = i}
    have e (i : Fin h) : Nonempty (F i ↪ Fin (a i)) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_fin]
      simpa [F,Fintype.card_subtype,count] using ha i
    let g := fun i => Classical.choice (e i)
    let f : P → K a := fun x => ⟨t x,g (t x) ⟨x,rfl⟩⟩
    refine ⟨f,?_,?_⟩
    · intro x y eq
      have key (i : Fin h) (x y : P) (hx : t x = i) (hy : t y = i)
          (eq : f x = f y) : x = y := by
        have cast (z : P) (hz : t z = i) : f z = ⟨i,g i ⟨z,hz⟩⟩ := by
          subst hz; rfl
        rw [cast x hx,cast y hy] at eq
        exact congrArg Subtype.val ((g i).injective (by simpa using eq))
      exact key _ _ _ rfl (congrArg K.level eq.symm) eq
    · intro x y hxy
      rcases hxy.eq_or_lt with rfl|lt
      · exact le_rfl
      exact (K_lt.mpr (ht lt)).le
  · rintro ⟨f,hi,hm⟩
    refine ⟨fun x => (f x).level,fun _ _ h => K_lt.mp
      (lt_of_le_of_ne (hm h.le) (hi.ne h.ne)),?_⟩
    intro i
    let tag (x : P) := (f x).key.val
    have le : (univ.filter (fun x => (f x).level = i)).card ≤ (range (a i)).card := by
      apply card_le_card_of_injOn tag
      · intro x hx
        rw [mem_range,← (mem_filter.mp hx).2]
        exact (f x).key.isLt
      · intro x hx y hy eq
        apply hi
        have e := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        unfold tag at eq
        generalize f x = X, f y = Y at e eq ⊢
        rcases X with ⟨j,k⟩
        rcases Y with ⟨l,u⟩
        change j = l at e
        subst l
        rw [show k = u from Fin.ext eq]
    simpa [count] using le

abbrev T (m : ℕ) := K (bin m)

theorem feasible_iff : Feasible P m ↔ Into P (T m) := ranks_iff

@[simp] theorem card_T (m : ℕ) : Fintype.card (T m) = 2^m := by
  rw [card_K,bin_sum]

theorem cube_rank {f : P → Cube m} (hf : Weak f) : Feasible P m := by
  let t : P → Fin (m+1) := fun x => ⟨(f x).card,by
    have c := card_le_univ (f x)
    rw [Fintype.card_fin] at c
    omega⟩
  refine ⟨t,?_,?_⟩
  · intro x y h
    exact card_lt_card (show f x ⊂ f y from
      ⟨hf.2 h.le,fun h' => h.ne (hf.1 (Subset.antisymm (hf.2 h.le) h'))⟩)
  · intro i
    have inc : (univ.filter (fun x => t x = i)).image f ⊆ powersetCard i.val univ := by
      intro X hX
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
      exact mem_powersetCard.mpr ⟨subset_univ _,congrArg Fin.val (mem_filter.mp hx).2⟩
    have c := card_le_card inc
    rw [card_image_of_injective _ hf.1,card_powersetCard,card_fin] at c
    exact c

theorem feasible_dim (P : Type) [Fintype P] [PartialOrder P] : Feasible P (dim P) := by
  obtain ⟨_,hf⟩ := dim_spec (P := P)
  exact cube_rank hf

theorem rank_exists (P : Type) [Fintype P] [PartialOrder P] : ∃ m, Feasible P m :=
  ⟨_,feasible_dim P⟩
def rho (P : Type) [Fintype P] [PartialOrder P] := Nat.find (rank_exists P)

theorem rho_spec (P : Type) [Fintype P] [PartialOrder P] : Feasible P (rho P) :=
  Nat.find_spec (rank_exists P)
theorem rho_le (f : Feasible P m) : rho P ≤ m := Nat.find_min' (rank_exists P) f
theorem rho_le_dim (P : Type) [Fintype P] [PartialOrder P] : rho P ≤ dim P :=
  rho_le (feasible_dim P)

theorem feasible_mono (f : Feasible P m) (le : m ≤ n) : Feasible P n := by
  obtain ⟨t,ht,ct⟩ := f
  let u : P → Fin (n+1) := fun x => ⟨(t x).val,by omega⟩
  refine ⟨u,fun _ _ h => ht h,?_⟩
  intro j
  by_cases p : j.val ≤ m
  · let i : Fin (m+1) := ⟨j.val,by omega⟩
    have eq : count u j = count t i := by
      unfold count
      congr 1
      exact filter_congr (fun _ _ => by simp [u,i,Fin.ext_iff])
    rw [eq]
    exact (ct i).trans (Nat.choose_le_choose j.val le)
  have eq : univ.filter (fun x => u x = j) = ∅ := by
    ext x
    simp
    intro hx
    have : (t x).val = j.val := congrArg Fin.val hx
    omega
  simp [count,eq]

theorem rho_iff : rho P ≤ m ↔ Feasible P m :=
  ⟨feasible_mono (rho_spec P),rho_le⟩

theorem volume (f : Feasible P m) : Fintype.card P ≤ 2^m := by
  obtain ⟨t,_,c⟩ := f
  rw [← count_sum t,← bin_sum]
  exact sum_le_sum (fun i _ => c i)

theorem dim_lt_size (P : Type) [Fintype P] [PartialOrder P] :
    dim P ≤ Fintype.card P - 1 := by
  obtain ⟨f,hf⟩ := dim_spec (P := P)
  obtain ⟨S,le,hS⟩ := small_key f univ (fun _ _ _ _ e => hf.1 e)
  rw [card_univ] at le
  let l := fun a => KeyEquiv S (.inl a)
  apply le_trans _ le
  apply dim_le
  refine ⟨fun x => takeBits l (f x),?_,fun _ _ h => take_mono _ (hf.2 h)⟩
  intro x y e
  apply hS x (mem_univ _) y (mem_univ _)
  intro i hi
  obtain ⟨a,rfl⟩ := key_hits S i hi
  dsimp only at e
  rw [←take_mem l (f x) a,e,take_mem]

def HasChain (P : Type) [PartialOrder P] (h : ℕ) := ∃ c : Fin h → P, StrictMono c
def Height (P : Type) [PartialOrder P] (h : ℕ) := HasChain P h ∧ ¬ HasChain P (h+1)

omit [Fintype P] in
theorem chain_le {t : P → Fin h} (ht : StrictMono t) (hc : HasChain P n) : n ≤ h := by
  obtain ⟨c,hc⟩ := hc
  simpa using Fintype.card_le_of_injective _ (ht.comp hc).injective

theorem chain_rho (c : HasChain P (m+1)) : m ≤ rho P := by
  obtain ⟨t,ht,_⟩ := rho_spec P
  exact Nat.le_of_succ_le_succ (chain_le ht c)

theorem height_of_chain (c : HasChain P (m+1)) (f : Feasible P m) :
    Height P (m+1) ∧ rho P = m := by
  obtain ⟨t,ht,_⟩ := f
  exact ⟨⟨c,fun hc => by have := chain_le ht hc; omega⟩,
    le_antisymm (rho_le ⟨t,ht,by assumption⟩) (chain_rho c)⟩

theorem K_chain (p : ∀ i, 0 < a i) : HasChain (K a) h :=
  ⟨fun i => ⟨i,⟨0,p i⟩⟩,fun _ _ l => K_lt.mpr l⟩

theorem K_feasible {a : Fin (m+1) → ℕ} (b : ∀ i, a i ≤ bin m i) :
    Feasible (K a) m := by
  obtain ⟨t,ht,ct⟩ := (ranks_iff (a := a)).mpr
    (show Into (K a) (K a) from ⟨id,Function.injective_id,monotone_id⟩)
  exact ⟨t,ht,fun i => (ct i).trans (b i)⟩

#print axioms rho_iff
#print axioms dim_lt_size
end
end OrdRanks
