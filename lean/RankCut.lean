import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Simultaneous forbidden rank bands for a family of long chains
GPT、甄喜亮、胡涵

We need only the indicated inequalities and injections. The two sides
delete different coordinates if necessary. Only ranks, never inclusion
of the two projected sets, are compared.
-/
namespace RankCut
open Finset
open scoped Classical
set_option maxHeartbeats 1800000
abbrev Cube (N : ℕ) := Finset (Fin (N+1))
abbrev Row (k M : ℕ) := Fin M × Fin k

structure Family (N k M : ℕ) where
  p : Cube N
  q : Cube N
  r : Cube N
  s : Cube N
  chain : Row (2*k) M → Cube N
  inject : Function.Injective chain
  mono : ∀ a (i j : Fin (2*k)), i < j → chain (a,i) ⊂ chain (a,j)
  pq : p ⊂ q
  rs : r ⊂ s
  lower : ∀ a (i : Fin (2*k)), i.val < k → chain (a,i) ⊂ p
  upper : ∀ a (i : Fin (2*k)), k ≤ i.val → s ⊂ chain (a,i)
  xr : ∀ a (i : Fin (2*k)), i.val < k → chain (a,i) ≠ r
  yq : ∀ a (i : Fin (2*k)), k ≤ i.val → chain (a,i) ≠ q

variable {N k M t l u : ℕ}

def band (N l u : ℕ) := ∑ j ∈ Ico l u, N.choose j

def lowerSide (U : Cube N) (l : ℕ) := U.powerset.filter fun X => X.card < l
def upperSide (U : Cube N) (u : ℕ) := U.powerset.filter fun X => u ≤ X.card

theorem counts (U V : Cube N) (hu : U.card=N) (hv : V.card=N)
    (hl : l ≤ u) (hn : u ≤ N+1) :
    (lowerSide U l).card + (upperSide V u).card + band N l u = 2^N := by
  have layers (C : Cube N) (hC : C.card=N) (T : Finset ℕ) :
      (C.powerset.filter fun X => X.card ∈ T).card = ∑ j ∈ T, N.choose j := by
    rw [←sum_card_fiberwise_eq_card_filter C.powerset T card]
    refine sum_congr rfl ?_
    intro j _
    have e : (C.powerset.filter fun X => X.card=j) = C.powersetCard j := by
      ext x; simp
    rw [e,card_powersetCard,hC]
  have a : (lowerSide U l).card = ∑ i ∈ range l, N.choose i := by
    simpa [lowerSide] using layers U hu (range l)
  have b : (upperSide V u).card = ∑ i ∈ Ico u (N+1), N.choose i := by
    rw [←layers V hv (Ico u (N+1))]
    apply congrArg Finset.card
    apply filter_congr
    intro Y hY
    have y := card_le_card (mem_powerset.mp hY)
    simp [show Y.card<N+1 by omega]
  rw [a,b,band]
  have v := sum_range_add_sum_Ico (fun i => N.choose i) hl
  have w := sum_range_add_sum_Ico (fun i => N.choose i) hn
  rw [Nat.sum_range_choose] at w
  rw [add_right_comm, v, w]

/-- An abstract cut with arbitrary forbidden vertices at the two ends. -/
theorem cut {R : Type} [Fintype R] {U V : Cube N} (hu : U.card=N) (hv : V.card=N)
    (hl : l ≤ u) (hn : u ≤ N+1) (X Y : R → Cube N)
    (xi : Function.Injective X) (yi : Function.Injective Y)
    (xs : ∀ a, X a ⊆ U) (ys : ∀ a, Y a ⊆ V)
    (gap : ∀ a, l ≤ (X a).card → u ≤ (Y a).card)
    (E F : Finset (Cube N)) (el : E ⊆ lowerSide U l) (fh : F ⊆ upperSide V u)
    (xe : ∀ a, X a ∉ E) (yf : ∀ a, Y a ∉ F) :
    Fintype.card R + band N l u + E.card + F.card ≤ 2^N := by
  classical
  let I := univ.filter fun a => (X a).card < l
  let J := univ.filter fun a => ¬(X a).card < l
  have left : I.image X ⊆ lowerSide U l \ E := by
    intro Z h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (xs _),(mem_filter.mp ha).2⟩,xe _⟩
  have right : J.image Y ⊆ upperSide V u \ F := by
    intro Z h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (ys _),
      gap _ (le_of_not_gt (mem_filter.mp ha).2)⟩,yf _⟩
  have ct : I.card + J.card = Fintype.card R :=
    (filter_card_add_filter_neg_card_eq_card _).trans card_univ
  have a := card_le_card left
  have b := card_le_card right
  rw [card_image_of_injective _ xi] at a
  rw [card_image_of_injective _ yi] at b
  have c := card_sdiff_add_card_eq_card el
  have d := card_sdiff_add_card_eq_card fh
  have e := counts U V hu hv hl hn
  omega

namespace Family
variable (f : Family N k M)

theorem growth (a : Fin M) (i j : Fin (2*k)) (h : i ≤ j) :
    (f.chain (a,i)).card + j.val ≤ (f.chain (a,j)).card + i.val := by
  have aux (z : ℕ) (lo : i.val ≤ z) (hi : z < 2*k) :
      (f.chain (a,i)).card + z ≤ (f.chain (a,⟨z,hi⟩)).card + i.val := by
    induction z,lo using Nat.le_induction with
    | base => exact le_rfl
    | succ z _ ih =>
      have hz : z < 2*k := by omega
      have p := ih hz
      have q := card_lt_card (f.mono a ⟨z,hz⟩ ⟨z+1,hi⟩ (Nat.lt_succ_self _))
      omega
  exact aux j.val h j.isLt

def left (t : ℕ) (z : Row (k-t) M) : Cube N :=
  f.chain (z.1,⟨z.2.val,by have := z.2.isLt; omega⟩)
def right (t : ℕ) (z : Row (k-t) M) : Cube N :=
  f.chain (z.1,⟨k+t+z.2.val,by have := z.2.isLt; omega⟩)

theorem left_inj (t : ℕ) : Function.Injective (f.left t) := by
  intro z w e
  have p := f.inject e
  exact Prod.ext (congrArg (fun i : Row (2*k) M => i.1) p) (Fin.ext (congrArg (fun i : Row (2*k) M => i.2.val) p))

theorem right_inj (t : ℕ) : Function.Injective (f.right t) := by
  intro z w e
  have p := f.inject e
  have q : k+t+z.2.val=k+t+w.2.val := congrArg (fun i => i.2.val) p
  exact Prod.ext (congrArg (fun i : Row (2*k) M => i.1) p) (Fin.ext (by omega))

theorem L (z : Row (k-t) M) : f.left t z ⊂ f.p ∧ f.left t z ≠ f.r :=
  ⟨f.lower _ _ (by dsimp; have := z.2.isLt; omega),
   f.xr _ _ (by dsimp; have := z.2.isLt; omega)⟩
theorem R' (z : Row (k-t) M) : f.s ⊂ f.right t z ∧ f.right t z ≠ f.q :=
  ⟨f.upper _ _ (by dsimp; omega),f.yq _ _ (by dsimp; omega)⟩

theorem gap_bound (z : Row (k-t) M) :
    (f.left t z).card + (k+t) ≤ (f.right t z).card := by
  have h := f.growth z.1 ⟨z.2.val,by have := z.2.isLt;omega⟩
    ⟨k+t+z.2.val,by have := z.2.isLt;omega⟩ (by change z.2.val ≤ k+t+z.2.val; omega)
  simp only [left,right] at *
  omega

include f in
private theorem obstruction_aux (kt : t < k) (fits : l+(k+t-1) ≤ N+1) (z : ℕ)
    (cases : z = 0 ∨ (z = 2 ∧ 2 ≤ l ∧ l+(k+t-1) ≤ N-1 ∧ 2 ≤ N)) :
    (k-t)*M + band N l (l+(k+t-1)) + z ≤ 2^N := by
  classical
  let u := l+(k+t-1)
  obtain ⟨a,aq,ap⟩ := exists_of_ssubset f.pq
  obtain ⟨b,bs,br⟩ := exists_of_ssubset f.rs
  let U : Cube N := univ.erase a
  let V : Cube N := univ.erase b
  have cu : U.card=N := by simp [U,card_erase_of_mem (mem_univ a)]
  have cv : V.card=N := by simp [V,card_erase_of_mem (mem_univ b)]
  let X := f.left t
  let Y := fun z => (f.right t z).erase b
  have xp (z) : X z ⊆ f.p := (f.L z).1.1
  have by' (z) : b ∈ f.right t z := (f.R' z).1.1 bs
  have xs (z) : X z ⊆ U := subset_erase.mpr ⟨subset_univ _,fun h => ap (xp z h)⟩
  have ys (z) : Y z ⊆ V := erase_subset_erase b (subset_univ _)
  have yi : Function.Injective Y := by
    intro i j e
    apply f.right_inj t
    simpa only [Y,insert_erase (by' i),insert_erase (by' j)] using
      congrArg (fun Z : Cube N => insert b Z) e
  have gap (z) (hz : l ≤ (X z).card) : u ≤ (Y z).card := by
    have q := f.gap_bound (t:=t) z
    unfold X at hz
    unfold Y u
    rw [card_erase_of_mem (by' z)]
    omega
  have cards : Fintype.card (Row (k-t) M) = (k-t)*M := by simp [Row,Nat.mul_comm]
  rcases cases with empty | ⟨two,low,high,nn⟩
  · have c := cut (l:=l) (u:=u) cu cv (by unfold u; omega) fits
      X Y (f.left_inj t) yi xs ys gap ∅ ∅ (empty_subset _) (empty_subset _)
      (by simp) (by simp)
    simpa only [cards,card_empty,empty,Nat.add_zero] using c
  subst z
  have leftLoss : ∃ E : Finset (Cube N), E ⊆ lowerSide U l ∧ (∀ z, X z ∉ E) ∧
          E.card = (if f.r = ∅ then 1 else 0) + (if f.q = univ then 0 else 1) := by
    have sub : ∃ L : Finset (Cube N), L ⊆ lowerSide U l ∧ (∀ z, X z ∉ L) ∧
        ∅ ∉ L ∧ L.card = if f.q = univ then 0 else 1 := by
      by_cases top : f.q=univ
      · exact ⟨∅,empty_subset _,by simp,by simp,by simp [top]⟩
      have miss : ∃ z, z ∉ f.q := by
        by_contra! h
        exact top (eq_univ_iff_forall.mpr h)
      obtain ⟨z,hz⟩ := miss
      have e : z ≠ a := fun h => hz (h.symm ▸ aq)
      have inU : ({z}:Cube N) ⊆ U := by simp [U,e]
      refine ⟨{{z}},singleton_subset_iff.mpr (mem_filter.mpr
        ⟨mem_powerset.mpr inU,by simp; omega⟩),?_,(fun e => by
          have v := mem_singleton.mp e
          have h := congrArg Finset.card v
          simp at h),by simp [top]⟩
      intro j h
      have o := mem_singleton.mp h
      exact hz (f.pq.1 (xp j (o.symm ▸ mem_singleton_self z)))
    obtain ⟨L,zq,out,ne,sz⟩ := sub
    by_cases empty : f.r = ∅
    · refine ⟨insert ∅ L,insert_subset (mem_filter.mpr ⟨mem_powerset.mpr
        (empty_subset _),by simp;omega⟩) zq,?_,?_⟩
      · intro i h
        exact (mem_insert.mp h).elim (fun e => (f.L i).2 (e.trans empty.symm)) (out i)
      · rw [card_insert_of_not_mem ne,sz,if_pos empty,Nat.add_comm]
    · exact ⟨L,zq,out,by rw [if_neg empty,zero_add,sz]⟩
  have rightLoss : ∃ F : Finset (Cube N), F ⊆ upperSide V u ∧ (∀ z, Y z ∉ F) ∧
          F.card = (if f.r = ∅ then 0 else 1) + (if f.q = univ then 1 else 0) := by
    have sub : ∃ R : Finset (Cube N), R ⊆ upperSide V u ∧ (∀ z, Y z ∉ R) ∧
        V ∉ R ∧ R.card = if f.r = ∅ then 0 else 1 := by
      by_cases emp : f.r = ∅
      · exact ⟨∅,empty_subset _,by simp,by simp,by simp [emp]⟩
      obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr emp
      have e : z ≠ b := fun h => br (h ▸ hz)
      have hv : z ∈ V := by simp [V,e]
      refine ⟨{V.erase z},singleton_subset_iff.mpr (mem_filter.mpr
        ⟨mem_powerset.mpr (erase_subset _ _),by rw [card_erase_of_mem hv,cv];exact high⟩),?_,?_,by simp [emp]⟩
      · intro j h
        have o := mem_singleton.mp h
        have hx : z ∈ Y j := mem_erase.mpr ⟨e,(f.R' j).1.1 (f.rs.1 hz)⟩
        rw [o] at hx
        exact not_mem_erase _ _ hx
      · intro h
        have o := mem_singleton.mp h
        exact not_mem_erase z V (o ▸ hv)
    obtain ⟨R,inc,out,ne,sz⟩ := sub
    by_cases top : f.q = univ
    · refine ⟨insert V R,insert_subset (mem_filter.mpr
        ⟨mem_powerset.mpr Subset.rfl,by unfold u;omega⟩) inc,?_,?_⟩
      · intro i h
        have eq := (mem_insert.mp h).resolve_right (out i)
        have all : f.right t i = univ := by
          simpa only [Y,V,insert_erase (by' i),insert_erase (mem_univ b)] using
            congrArg (fun Z : Cube N => insert b Z) eq
        exact (f.R' i).2 (all.trans top.symm)
      · rw [card_insert_of_not_mem ne,sz,if_pos top]
    · exact ⟨R,inc,out,by rw [if_neg top,add_zero,sz]⟩
  obtain ⟨E,el,xe,ce⟩ := leftLoss
  obtain ⟨F,fh,yf,cf⟩ := rightLoss
  have h := cut (l:=l) (u:=u) cu cv (by unfold u;omega) (by unfold u;omega)
    X Y (f.left_inj t) yi xs ys gap E F el fh xe yf
  have ceq : E.card + F.card = 2 := by rw [ce,cf];split_ifs <;> decide
  rw [cards,add_assoc _ E.card,ceq] at h
  exact h

include f in
theorem any_band (kt : t < k) (fits : l+(k+t-1) ≤ N+1) :
    (k-t)*M + band N l (l+(k+t-1)) ≤ 2^N :=
  f.obstruction_aux kt fits 0 (Or.inl rfl)

include f in
theorem obstruction (kt : t < k) (low : 2 ≤ l) (high : l+(k+t-1) ≤ N-1)
    (nn : 2 ≤ N) :
    (k-t)*M + band N l (l+(k+t-1)) + 2 ≤ 2^N :=
  f.obstruction_aux kt (by omega) 2 (Or.inr ⟨rfl, low, high, nn⟩)

/-- A saturated instance of Section 5 cannot fit once the discarded
    band covers the surplus plus the rounding loss. -/
theorem saturated {b : ℕ} (hk : 0 < k) (low : 2 ≤ l)
    (high : l+(k-1) ≤ N-1) (nn : 2 ≤ N)
    (huge : 2^N + k ≤ 2^(b+1) + band N l (l+(k-1))) :
    IsEmpty (Family N k ((2^(b+1) - 2) / k)) := by
  constructor
  intro g
  have c := g.obstruction (t:=0) (l:=l) hk low high nn
  simp only [Nat.sub_zero,Nat.add_zero] at c
  have a := Nat.mod_add_div (2^(b+1) - 2) k
  have e := Nat.mod_lt (2^(b+1) - 2) hk
  omega

theorem saturated_base {b : ℕ} (hk : 2 ≤ k) (room : k + 1 ≤ b) :
    IsEmpty (Family (b+1) k ((2^(b+1) - 2) / k)) := by
  let l := (b + 2 - (k-1)) / 2
  have center : (b+1)/2 ∈ Ico l (l+(k-1)) := by
    rw [mem_Ico]
    unfold l
    omega
  have p : (b+1).choose ((b+1)/2) ≤ band (b+1) l (l+(k-1)) :=
    single_le_sum (f := fun j => (b+1).choose j) (fun _ _ => Nat.zero_le _) center
  have w := Nat.choose_le_middle 1 (b+1)
  rw [Nat.choose_one_right] at w
  exact saturated (b:=b) (l:=l) (by omega) (by unfold l; omega)
    (by unfold l; omega) (by omega) (by omega)

#print axioms saturated_base
#print axioms any_band
#print axioms obstruction
#print axioms saturated

/-- In eleven dimensions using a shifted pair (t = 1) beats the unshifted
    upper bound of 186 for three points on each side. -/
theorem eleven (g : Family 10 3 M) : M ≤ 175 := by
  have v := g.obstruction (t:=1) (l:=4) (by decide) (by decide) (by decide) (by decide)
  have w : band 10 4 (4+(3+1-1)) = 672 := by decide +kernel
  rw [w] at v
  omega

#print axioms eleven
end Family
end RankCut
