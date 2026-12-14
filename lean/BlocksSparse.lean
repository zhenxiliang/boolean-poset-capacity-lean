import Dimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Sparse distributions and simultaneous rounding in all time intervals

GPT、甄喜亮、胡涵

Each row corresponds to a component. Each column of the load vector is a prefix.
A vacant option permits thinning the distributions in reverse time. The resulting
supports are nested, so the only errors on *any* interval occur in the mixed rows
at its right endpoint.
-/

open Finset
open scoped Classical
noncomputable section

namespace Blocks
set_option maxHeartbeats 800000
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]

def refines (x y : I → J → ℝ) : Prop := ∀ i j, 0 < x i j → 0 < y i j

def Stochastic (x : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ ∀ i, ∑ j, x i j = 1

def load (u : I → J → V → ℝ) (x : I → J → ℝ) (v : V) :=
  ∑ i, ∑ j, x i j * u i j v

theorem sparse_vec {D : Type} [Fintype D]
    (u : D → V → ℝ) (x : D → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ y : D → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ i, 0 < y i → 0 < x i) ∧
      (∀ v, ∑ i, y i * u i v = ∑ i, x i * u i v) ∧
      (univ.filter fun i => 0 < y i).card ≤ Fintype.card V := by
  let A (y : D → ℝ) := univ.filter fun i => 0 < y i
  let ok (y : D → ℝ) := (∀ i, 0 ≤ y i) ∧ (∀ i, 0 < y i → 0 < x i) ∧
      ∀ v, ∑ i, y i * u i v = ∑ i, x i * u i v
  have ex : ∃ n, ∃ y, ok y ∧ (A y).card = n := ⟨_,x,⟨hx,fun _ h => h,fun _ => rfl⟩,rfl⟩
  obtain ⟨y,⟨hy,sub,eq⟩,hycard⟩ := Nat.find_spec ex
  refine ⟨y,hy,sub,eq,?_⟩
  by_contra h
  let S := A y
  have mem (i : D) : i ∈ S ↔ 0 < y i := by simp [S,A]
  have dep : ¬ LinearIndependent ℝ (fun i : S => u i) := by
    intro l
    have z := l.fintype_card_le_finrank
    rw [Fintype.card_coe,Module.finrank_pi] at z
    exact h z
  obtain ⟨w,hw,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  obtain ⟨g,hg,hg'⟩ : ∃ g : S → ℝ, (∑ j, g j • u j = 0) ∧ 0 < g i := by
    rcases lt_or_gt_of_ne hi with e|e
    · exact ⟨fun j => -w j,by simp only [neg_smul,sum_neg_distrib,hw,neg_zero],neg_pos.mpr e⟩
    · exact ⟨w,hw,e⟩
  let d : D → ℝ := fun a => if ha : a ∈ S then g ⟨a,ha⟩ else 0
  have hd (a : S) : d a = g a := by simp [d,a.property]
  have hd0 (v : V) : ∑ a, d a * u a v = 0 := by
    rw [← sum_subset (subset_univ S) (fun a _ ha => by simp [d,ha])]
    rw [sum_subtype S (p := fun a => a ∈ S) (fun _ => Iff.rfl)]
    have z := congrFun hg v
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,hd] using z
  have hit : (univ.filter fun a => 0 < d a).Nonempty :=
    ⟨i,mem_filter.mpr ⟨mem_univ _,(hd i).symm ▸ hg'⟩⟩
  obtain ⟨a,ha,minim⟩ := exists_min_image _ (fun a => y a / d a) hit
  have pos := (mem_filter.mp ha).2
  have am : a ∈ S := by
    by_contra k
    simp [d,k] at pos
  let t := y a / d a
  have ht : 0 < t := div_pos ((mem a).mp am) pos
  let z := fun b => y b - t * d b
  have hz (b) : 0 ≤ z b := by
    apply sub_nonneg.mpr
    by_cases p : 0 < d b
    · exact (le_div_iff₀ p).mp (minim b (mem_filter.mpr ⟨mem_univ _,p⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt p)).trans (hy _)
  have inc : A z ⊆ S := by
    intro b hb
    by_contra k
    have e := (mem_filter.mp hb).2
    exact k ((mem b).mpr (by simpa [z,d,k] using e))
  have hlt : A z ⊂ S := by
    refine (ssubset_iff_of_subset inc).mpr ⟨a,am,?_⟩
    simp [A,z,t,div_mul_cancel₀ _ pos.ne']
  have okz : ok z := by
    refine ⟨hz,fun b p => sub _ ((mem b).mp (inc (mem_filter.mpr ⟨mem_univ _,p⟩))),?_⟩
    intro v
    simp only [z,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,hd0,eq,mul_zero,sub_zero]
  have := Nat.find_min' ex ⟨z,okz,rfl⟩
  exact (not_lt_of_ge (hycard.le.trans this)) (card_lt_card hlt)

def mixed (x : I → J → ℝ) := univ.filter fun i => ∃ j k, j ≠ k ∧ 0 < x i j ∧ 0 < x i k

theorem mem_mixed {x : I → J → ℝ} {i : I} :
    i ∈ mixed x ↔ ∃ j k, j ≠ k ∧ 0 < x i j ∧ 0 < x i k := by simp [mixed]

theorem sparse (u : I → J → V → ℝ) (x : I → J → ℝ) (hx : Stochastic x) :
    ∃ y, Stochastic y ∧ refines y x ∧ load u y = load u x ∧
      (mixed y).card ≤ Fintype.card V := by
  let a : I × J → I ⊕ V → ℝ := fun p =>
    Sum.elim (fun i => if i = p.1 then 1 else 0) (u p.1 p.2)
  obtain ⟨b,nonneg,sub,e,c⟩ := sparse_vec a (fun p => x p.1 p.2) (fun p => hx.1 _ _)
  let y : I → J → ℝ := fun i j => b (i,j)
  have row (i : I) : ∑ j, y i j = 1 := by
    have z := e (.inl i)
    simp only [Fintype.sum_prod_type,a,Sum.elim_inl,mul_ite,mul_one,mul_zero,
      ← ite_sum_zero,sum_ite_eq,mem_univ,ite_true,hx.2] at z
    rw [sum_comm] at z
    simpa only [sum_ite_eq,mem_univ,ite_true] using z
  refine ⟨y,⟨fun i j => nonneg (i,j),row⟩,fun i j => sub (i,j),?_,?_⟩
  · funext v
    simpa only [load,y,Fintype.sum_prod_type,a,Sum.elim_inr] using e (.inr v)
  · rw [Fintype.card_sum] at c
    let T (i : I) := univ.filter fun j => 0 < y i j
    have bound (i : I) : 1 + (if i ∈ mixed y then 1 else 0) ≤ (T i).card := by
      split
      · rename_i hm
        obtain ⟨j,k,ne,hj,hk⟩ := (mem_filter.mp hm).2
        exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,k,mem_filter.mpr ⟨mem_univ _,hk⟩,ne⟩
      · have p : 0 < ∑ j, y i j := by rw [row]; exact zero_lt_one
        obtain ⟨j,hj,ej⟩ := exists_ne_zero_of_sum_ne_zero p.ne'
        exact card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,lt_of_le_of_ne (nonneg _) (Ne.symm ej)⟩⟩
    have tot : ∑ i, (T i).card = (univ.filter fun p => 0 < b p).card := by
      simp only [T,y,card_filter,Fintype.sum_prod_type]
    have l := sum_le_sum (s := univ) (fun i _ => bound i)
    simp only [tot,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,sum_boole,
      filter_mem_eq_inter,univ_inter] at l
    simp only [tot,Nat.cast_id] at l
    omega

def Subprob (x : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ ∀ i, ∑ j, x i j ≤ 1

def bad (x : I → J → ℝ) := univ.filter fun i => ∃ j, 0 < x i j ∧ x i j ≠ 1

theorem sparse_subprob (u : I → J → V → ℝ) (x : I → J → ℝ) (hx : Subprob x) :
    ∃ y, Subprob y ∧ refines y x ∧ load u y = load u x ∧
      (bad y).card ≤ Fintype.card V ∧ ∀ i, (∑ j, x i j) = 1 → (∑ j, y i j) = 1 := by
  let a : I → Option J → V → ℝ := fun i j => j.elim 0 (u i)
  let b : I → Option J → ℝ := fun i j => j.elim (1 - ∑ k, x i k) (x i)
  have hb : Stochastic b := by
    constructor
    · intro i j
      cases j
      · exact sub_nonneg.mpr (hx.2 i)
      · exact hx.1 _ _
    · intro i
      rw [Fintype.sum_option]
      exact sub_add_cancel _ _
  obtain ⟨z,hz,sub,eq,c⟩ := sparse a b hb
  let y := fun i j => z i (some j)
  have row (i : I) : z i none + ∑ j, y i j = 1 := by
    simpa only [Fintype.sum_option] using hz.2 i
  refine ⟨y,⟨fun i j => hz.1 _ _,fun i => by linarith [row i,hz.1 i none]⟩,
    fun i j => sub i (some j),?_,?_,?_⟩
  · funext v
    simpa [load,Fintype.sum_option,a,b,y] using congrFun eq v
  · refine le_trans (card_le_card ?_) c
    intro i hi
    obtain ⟨j,p,q⟩ := (mem_filter.mp hi).2
    by_contra hm
    have h (k : Option J) (_ : k ∈ univ) (ne : k ≠ some j) : z i k = 0 := by
      by_contra h'
      exact hm (mem_mixed.mpr ⟨k,some j,ne,
        lt_of_le_of_ne (hz.1 _ _) (Ne.symm h'),p⟩)
    have e := hz.2 i
    rw [sum_eq_single_of_mem (some j) (mem_univ _) h] at e
    exact q e
  · intro i h
    have k : z i none ≤ 0 := by
      exact le_of_not_gt (fun p => (show ¬0 < 1 - ∑ j, x i j by rw [h,sub_self]; exact lt_irrefl _) (sub _ none p))
    linarith [row i,hz.1 i none]

structure Stream (u : I → J → V → ℝ) (rate : V → ℝ) (n : ℕ)
    (x : ℕ → I → J → ℝ) : Prop where
  prob : ∀ k, k ≤ n → Subprob (x k)
  card : ∀ k, k ≤ n → (bad (x k)).card ≤ Fintype.card V
  eq : ∀ k, k ≤ n → ∀ v, load u (x k) v = k * rate v
  inc : ∀ a b, a ≤ b → b ≤ n → refines (x a) (x b)
  start : ∀ i j, x 0 i j = 0

private theorem stream (u : I → J → V → ℝ) (rate : V → ℝ) (n : ℕ)
    (w : I → J → ℝ) (hw : Subprob w)
    (he : ∀ v, load u w v = n * rate v) :
    ∃ x, Stream u rate n x ∧ refines (x n) w ∧
      (0 < n → ∀ i, (∑ j, w i j) = 1 → (∑ j, x n i j) = 1) := by
  induction n generalizing w with
  | zero =>
    refine ⟨fun _ _ _ => 0,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
      simp [Subprob,bad,load,refines]
  | succ n ih =>
    obtain ⟨z,hz,sub,eq,c,row⟩ := sparse_subprob u w hw
    let t : ℝ := n / ((n:ℝ)+1)
    have ht : 0 ≤ t := by unfold t; positivity
    have ht' : t ≤ 1 := by unfold t; exact div_le_one_of_le₀ (by linarith) (by positivity)
    let y := fun i j => t * z i j
    have hy : Subprob y := by
      refine ⟨fun i j => mul_nonneg ht (hz.1 i j),?_⟩
      intro i
      rw [show (∑ j, y i j) = t * ∑ j, z i j from (mul_sum _ _ _).symm]
      exact (mul_le_of_le_one_right ht (hz.2 i)).trans ht'
    have rel : refines y z := by
      intro i j e
      exact pos_of_mul_pos_right e ht
    have ey (v) : load u y v = n * rate v := by
      have et : load u y v = t * load u z v := by
        simp only [load,y,mul_assoc,mul_sum]
      rw [et,eq,he,Nat.cast_succ,← mul_assoc]
      rw [show t * ((n:ℝ)+1) = n from div_mul_cancel₀ _ (by positivity)]
    obtain ⟨x,hx,refx,_⟩ := ih y hy ey
    let r := fun k => if k ≤ n then x k else z
    have en : r (n+1) = z := if_neg (by omega)
    refine ⟨r,⟨?_,?_,?_,?_,?_⟩,by rw [en]; exact sub,fun _ => by rw [en]; exact row⟩
    · intro k _
      unfold r
      split
      · exact hx.prob _ ‹_›
      · exact hz
    · intro k _
      unfold r
      split
      · exact hx.card _ ‹_›
      · exact c
    · intro k hk v
      by_cases h : k ≤ n
      · rw [show r k = x k from if_pos h,hx.eq k h]
      · rw [show k = n+1 by omega,en,eq,he]
    · intro a b ab bn i j
      unfold r
      split
      · rename_i ha
        split
        · exact hx.inc _ _ ab ‹_› _ _
        · exact fun p => rel _ _ (refx _ _ (hx.inc a n ha le_rfl _ _ p))
      · rw [if_neg (show ¬b ≤ n by omega)]
        exact id
    · simpa only [r,Nat.zero_le,ite_true] using hx.start

/-- Choose one positive option per row, and give it an integral start time.
Any interval of length b-a carries at most b-a + |V| h units in any one column. -/
theorem windows (u : I → J → V → ℝ) (w : I → J → ℝ) (hw : Stochastic w)
    (h T : ℕ) (hT : 0 < T) (hu : ∀ i j v, u i j v ∈ Set.Icc 0 (h:ℝ))
    (cap : ∀ v, load u w v ≤ T) :
    ∃ (t : I → ℕ) (f : I → J), (∀ i, 0 < t i ∧ t i ≤ T ∧ 0 < w i (f i)) ∧
      ∀ a b, a ≤ b → b ≤ T → ∀ v,
        ∑ i, (if a < t i ∧ t i ≤ b then u i (f i) v else 0) ≤
        ((b:ℝ) - a) + Fintype.card V * (h:ℝ) := by
  let rate := fun v => load u w v / T
  have pt : (0:ℝ) < T := by exact_mod_cast hT
  have leone (v) : rate v ≤ 1 := div_le_one_of_le₀ (cap v) pt.le
  have he (v) : load u w v = T * rate v := (mul_div_cancel₀ _ pt.ne').symm
  obtain ⟨x,hx,refx,rows⟩ := stream u rate T w ⟨hw.1,fun i => (hw.2 i).le⟩ he
  have start (i : I) : ∃ k, ∃ j, 0 < x k i j := by
    have pos : 0 < ∑ j, x T i j := by rw [rows hT i (hw.2 i)]; exact zero_lt_one
    obtain ⟨j,_,p⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
    exact ⟨T,j,lt_of_le_of_ne ((hx.prob T le_rfl).1 _ _) (Ne.symm p)⟩
  let t := fun i => Nat.find (start i)
  choose f hf using fun i => (show ∃ j, 0 < x (t i) i j from Nat.find_spec (start i))
  have early (i : I) (a : ℕ) (e : a < t i) (j : J) : x a i j ≤ 0 :=
    le_of_not_gt (fun p => Nat.find_min (start i) e ⟨j,p⟩)
  have ti (i) : t i ≤ T := by
    by_contra! e
    have l := sum_nonpos (s := univ) (fun j _ => early i T e j)
    rw [rows hT i (hw.2 i)] at l
    exact (not_le_of_gt zero_lt_one) l
  have p (i b) (hb : b ≤ T) (e : t i ≤ b) : 0 < x b i (f i) :=
    hx.inc _ _ e hb _ _ (hf i)
  refine ⟨t,f,?_,?_⟩
  · intro i
    refine ⟨?_, ti i, refx _ _ (p i T le_rfl (ti i))⟩
    apply Nat.pos_of_ne_zero
    intro e
    have z := hf i
    rw [e,hx.start] at z
    exact lt_irrefl _ z
  intro a b ab bt v
  let c := fun k i => ∑ j, x k i j * u i j v
  have left (i : I) : c a i ≤ h := by
    calc
      _ ≤ ∑ j, x a i j * (h:ℝ) := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hu _ _ _).2 ((hx.prob a (ab.trans bt)).1 _ _)
      _ ≤ h := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (Nat.cast_nonneg _) ((hx.prob a (ab.trans bt)).2 i)
  have right (i : I) : 0 ≤ c b i := sum_nonneg fun j _ =>
    mul_nonneg ((hx.prob b bt).1 _ _) (hu _ _ _).1
  have zero (i : I) (e : a < t i) : c a i ≤ 0 := sum_nonpos fun j _ =>
    mul_nonpos_of_nonpos_of_nonneg (early i a e j) (hu _ _ _).1
  have bound (i) :
      (if a < t i ∧ t i ≤ b then u i (f i) v else 0) + c a i ≤
      c b i + (if i ∈ bad (x b) then (h:ℝ) else 0) := by
    by_cases r : i ∈ bad (x b)
    · rw [if_pos r]
      split
      · rename_i e
        linarith [zero i e.1,right i,(hu i (f i) v).2]
      · linarith [left i,right i]
    rw [if_neg r,add_zero]
    have below (j : J) (e : 0 < x b i j) : u i j v ≤ c b i := by
      have eq : x b i j = 1 := by
        exact of_not_not fun z => r (mem_filter.mpr ⟨mem_univ _,j,e,z⟩)
      have k := single_le_sum (s := univ) (f := fun k => x b i k * u i k v)
        (fun k _ => mul_nonneg ((hx.prob b bt).1 _ _) (hu _ _ _).1) (mem_univ j)
      dsimp only at k
      rw [eq,one_mul] at k
      exact k
    split
    · rename_i e
      exact (add_le_of_nonpos_right (zero i e.1)).trans (below _ (p i b bt e.2))
    rw [zero_add]
    calc
      _ ≤ ∑ j, x a i j * c b i := by
        refine sum_le_sum fun j _ => ?_
        rcases ((hx.prob a (ab.trans bt)).1 i j).eq_or_lt with e|e
        · rw [← e,zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left (below j (hx.inc _ _ ab bt i j e)) e.le
      _ ≤ c b i := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (right i) ((hx.prob a (ab.trans bt)).2 i)
  have s := sum_le_sum (s := univ) (fun i _ => bound i)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter (fun i => i ∈ bad (x b)),filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul] at s
  have diff : load u (x b) v - load u (x a) v ≤ (b:ℝ) - a := by
    rw [hx.eq _ bt,hx.eq _ (ab.trans bt),← sub_mul]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (by exact_mod_cast ab)) (leone v)
  have lc : ((bad (x b)).card:ℝ) * h ≤ Fintype.card V * (h:ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (hx.card b bt)) (Nat.cast_nonneg _)
  change (∑ i, c b i) - (∑ i, c a i) ≤ (b:ℝ) - a at diff
  linarith

#print axioms sparse
#print axioms windows

end Blocks
end

