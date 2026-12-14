import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# A sharp obstruction for components of order four
GPT、甄喜亮、胡涵

The vertices p,q,r,s and M disjoint four-element chains are labelled in
B_(N+1). We only assume those inequalities and noncollisions needed by
the proof. Thus every weak embedding of P_M has to satisfy the conclusion.
-/
namespace FourChains
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

abbrev Bit (N : ℕ) := Fin (N+1)
abbrev Cube (N : ℕ) := Finset (Bit N)
abbrev Row (M : ℕ) := Fin M × Bool

structure System (N M : ℕ) where
  p : Cube N
  q : Cube N
  r : Cube N
  s : Cube N
  x : Row M → Cube N
  y : Row M → Cube N
  pq : p ⊂ q
  rs : r ⊂ s
  xx : ∀ i, x (i,false) ⊂ x (i,true)
  xy : ∀ i, x (i,true) ⊂ y (i,false)
  yy : ∀ i, y (i,false) ⊂ y (i,true)
  xp : ∀ z, x z ⊂ p
  sy : ∀ z, s ⊂ y z
  xi : Function.Injective x
  yi : Function.Injective y
  diff : ∀ i j, x i ≠ y j
  xr : ∀ z, x z ≠ r
  yq : ∀ z, y z ≠ q

variable {N M : ℕ} (t : System N M)

theorem separated (a b : Bit N) (ha : a ∉ t.p) (hb : b ∈ t.s) (ne : a ≠ b) :
    2*(2*M) + 2^(N-1) ≤ 2^(N+1) := by
  classical
  let U : Cube N := (univ.erase a).erase b
  let F := (univ : Finset (Row M)).image t.x ∪ univ.image t.y
  let Z := U.powerset.image (insert a)
  have dis : Disjoint (univ.image t.x) (univ.image t.y) := by
    apply disjoint_left.mpr
    intro X hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,h⟩ := mem_image.mp hy
    exact t.diff i j h.symm
  have hf : F.card = 2*(2*M) := by
    simp only [F,card_union_of_disjoint dis,card_image_of_injective _ t.xi,
      card_image_of_injective _ t.yi,card_univ,Row,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin]
    omega
  have hz : Z.card = 2^(N-1) := by
    have inj : Set.InjOn (fun X : Cube N => insert a X) (↑U.powerset : Set (Cube N)) := by
      intro X hx Y hy eq
      have out : a ∉ U := by simp [U]
      have ax : a ∉ X := fun h => out (mem_powerset.mp hx h)
      have ay : a ∉ Y := fun h => out (mem_powerset.mp hy h)
      simpa [ax,ay] using congrArg (fun V : Cube N => V.erase a) eq
    have ub : b ∈ (univ : Cube N).erase a := by simp [ne.symm]
    unfold Z; rw [card_image_of_injOn inj,card_powerset]
    simp [U,card_erase_of_mem ub,card_erase_of_mem (mem_univ a),Bit]
  have dz : Disjoint F Z := by
    apply disjoint_left.mpr
    intro X hx hy
    obtain ⟨Y,uy,rfl⟩ := mem_image.mp hy
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,_,e⟩ := mem_image.mp h
      exact ha ((t.xp i).1 (e.symm ▸ mem_insert_self a Y))
    · obtain ⟨i,_,e⟩ := mem_image.mp h
      have bin : b ∈ insert a Y := e ▸ (t.sy i).1 hb
      have out : b ∉ U := by simp [U]
      exact out (mem_powerset.mp uy ((mem_insert.mp bin).resolve_left ne.symm))
  have h := card_le_univ (F ∪ Z)
  rw [card_union_of_disjoint dz,hf,hz,Fintype.card_finset,Fintype.card_fin] at h
  exact h

/-- A strict matching misses a complete middle rank in cardinality. -/
theorem rank_cut (U : Cube N) (hU : U.card = N) (k : ℕ) (hk : 0<k) (hkn : k<N)
    (X Y : Row M → Cube N) (xi : Function.Injective X) (yi : Function.Injective Y)
    (lo : ∀ i, X i ≠ ∅) (hi : ∀ i, Y i ⊂ U)
    (rise : ∀ i, X i ⊂ Y i) :
    2*M + 2 + N.choose k ≤ 2^N := by
  classical
  let f := fun i => if (X i).card < k then X i else Y i
  have shape (i) : (f i).card ≠ k ∧ f i ≠ ∅ ∧ f i ⊂ U := by
    have a := card_lt_card (rise i)
    dsimp [f]
    split
    · exact ⟨by omega,lo i,Finset.ssubset_of_subset_of_ssubset (rise i).1 (hi i)⟩
    · refine ⟨by omega,?_,hi i⟩
      intro h
      rw [h,card_empty] at a
      omega
  have inj : Function.Injective f := by
    intro i j e
    have a := card_lt_card (rise i)
    have b := card_lt_card (rise j)
    dsimp [f] at e
    split at e <;> split at e
    · exact xi e
    · have c := congrArg Finset.card e; omega
    · have c := congrArg Finset.card e; omega
    · exact yi e
  let L := U.powersetCard k
  let V := (univ.image f) ∪ L
  have dij : Disjoint (univ.image f) L := by
    apply disjoint_left.mpr
    intro X hx h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (shape i).1 (mem_powersetCard.mp h).2
  have good (Z) (hz : Z ∈ V) : Z ⊆ U ∧ Z ≠ ∅ ∧ Z ≠ U := by
    rcases mem_union.mp hz with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨(shape i).2.2.1,(shape i).2.1,(Finset.ssubset_iff_subset_ne.mp (shape i).2.2).2⟩
    · obtain ⟨sub,count⟩ := mem_powersetCard.mp h
      refine ⟨sub,?_,?_⟩
      · intro e; rw [e,card_empty] at count; omega
      · intro e; rw [e,hU] at count; omega
  have a : U ∉ V := fun h => (good U h).2.2 rfl
  have b : (∅ : Cube N) ∉ insert U V := by
    intro e
    rcases mem_insert.mp e with h|h
    · rw [← h,card_empty] at hU; omega
    · exact (good ∅ h).2.1 rfl
  have sub : insert ∅ (insert U V) ⊆ U.powerset := by
    intro Z hz
    rw [mem_powerset]
    rcases mem_insert.mp hz with h|h
    · rw [h]; exact empty_subset _
    rcases mem_insert.mp h with h|h
    · rw [h]
    exact (good Z h).1
  have z := card_le_card sub
  rw [card_insert_of_not_mem b,card_insert_of_not_mem a,card_powerset,hU] at z
  simp only [V,card_union_of_disjoint dij,card_image_of_injective _ inj,
      card_univ,Row,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,L,card_powersetCard,hU] at z
  omega

include t in
theorem upper (k : ℕ) (hk : 0<k) (hkn : k<N) (hw : 4*(N.choose k+2) ≤ 2^N) :
    2*M + 2 + N.choose k ≤ 2^N := by
  classical
  by_cases apart : ∃ a b : Bit N, a ∉ t.p ∧ b ∈ t.s ∧ a ≠ b
  · obtain ⟨a,b,ha,hb,e⟩ := apart
    have h := separated t a b ha hb e
    rw [pow_succ] at h
    have l : 2^N = 2^(N-1)*2 := by
      rw [← pow_succ,show N-1+1=N by omega]
    omega
  obtain ⟨a,aq,ap⟩ := exists_of_ssubset t.pq
  obtain ⟨b,bs,br⟩ := exists_of_ssubset t.rs
  have e : a=b := by
    by_contra ne
    exact apart ⟨a,b,ap,bs,ne⟩
  subst b
  let U : Cube N := univ.erase a
  have hu : U.card = N := by simp [U,card_erase_of_mem (mem_univ a),Bit]
  have unique (c : Bit N) (h : c ∈ t.s) : c=a := by
    by_contra ne
    exact apart ⟨a,c,ap,h,fun z => ne z.symm⟩
  have emp : t.r = ∅ := by
    ext c
    simp only [not_mem_empty,iff_false]
    intro cr
    have e := unique c (t.rs.1 cr)
    subst c
    exact br cr
  have top : t.q = univ := by
    apply eq_univ_of_forall
    intro c
    by_cases cp : c ∈ t.p
    · exact t.pq.1 cp
    · have ca : c=a := by
        exact Classical.byContradiction (fun h => apart ⟨c,a,cp,bs,h⟩)
      rwa [ca]
  have ax (i) : a ∉ t.x i := fun h => ap ((t.xp i).1 h)
  have ay (i) : a ∈ t.y i := (t.sy i).1 bs
  let Y := fun i => (t.y i).erase a
  have yi : Function.Injective Y := by
    intro i j e
    apply t.yi
    simpa only [Y,insert_erase (ay i),insert_erase (ay j)]
      using congrArg (fun V : Cube N => insert a V) e
  have hi (i) : Y i ⊂ U := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨erase_subset_erase a (subset_univ _),?_⟩
    intro e
    have eq : t.y i = univ := by
      simpa only [Y,U,insert_erase (ay i),insert_erase (mem_univ a)] using
        congrArg (fun V : Cube N => insert a V) e
    exact t.yq i (eq.trans top.symm)
  have mid (i) : t.x (i,true) ⊆ Y (i,false) :=
    subset_erase.mpr ⟨(t.xy i).1,ax _⟩
  have rise (i : Row M) : t.x i ⊂ Y i := by
    rcases i with ⟨i,b⟩
    cases b with
    | false => exact Finset.ssubset_of_ssubset_of_subset (t.xx i) (mid i)
    | true =>
      apply Finset.ssubset_of_subset_of_ssubset (mid i)
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨erase_subset_erase a (t.yy i).1,fun eq => by
          have c : (i,false) = (i,true) := yi eq
          cases c⟩
  exact rank_cut U hu k hk hkn t.x Y t.xi yi (fun i e => t.xr i (e.trans emp.symm)) hi rise

/-- In eleven coordinates at most 385 four-point chains fit. -/
theorem at_eleven {m : ℕ} (f : System 10 m) : m ≤ 385 := by
  have w : Nat.choose 10 5 = 252 := by decide +kernel
  have h := upper f 5 (by decide) (by decide) (by decide +kernel)
  rw [w] at h
  omega

#print axioms separated
#print axioms rank_cut
#print axioms upper
#print axioms at_eleven
end FourChains
