import TenSlack
import TenColor
import LongCone
import OrdPath

/-! Exact dyadic capacity and actual dimension obstruction in the large
component regime, including empty residual prefix and arbitrary stem. -/
open Finset BooleanExtensions Blocks OrdRanks
open scoped Classical
noncomputable section
namespace LargeBlock
set_option maxHeartbeats 1400000
variable {a R k D b h n : ℕ}

inductive V (a R k D : ℕ) where
  | sk : Fin (a+R+1) → V a R k D
  | chain : Fin k → V a R k D
  | dot : Fin D → V a R k D
deriving DecidableEq

def enumV : (Fin (a+R+1) ⊕ Fin k ⊕ Fin D) ≃ V a R k D where
  toFun
    | .inl i => .sk i
    | .inr (.inl i) => .chain i
    | .inr (.inr i) => .dot i
  invFun
    | .sk i => .inl i
    | .chain i => .inr (.inl i)
    | .dot i => .inr (.inr i)
  left_inv := by rintro (i|i|i) <;> rfl
  right_inv := by intro i; cases i <;> rfl

instance : Fintype (V a R k D) := Fintype.ofEquiv _ enumV

def rel : V a R k D → V a R k D → Prop
  | .sk i, .sk j => i ≤ j
  | .sk i, .chain _ | .sk i, .dot _ => i.val ≤ a
  | .chain i, .chain j => i ≤ j
  | .dot i, .dot j => i = j
  | _, _ => False

instance : PartialOrder (V a R k D) where
  le := rel
  le_refl := by intro x; cases x <;> simp [rel]
  le_antisymm := by
    intro x y
    cases x <;> cases y <;> simp [rel] <;> first | exact fun e f => le_antisymm e f | exact fun e _ => e
  le_trans := by
    intro x y z
    cases x <;> cases y <;> cases z <;> simp [rel] <;> intros <;> omega

def A (a R k D : ℕ) : Set (V a R k D)
  | .sk _ => False
  | _ => True

@[simp] theorem outside (x : V a R k D) :
    x ∈ A a R k D ↔ (match x with | .sk _ => False | _ => True) := by
  cases x <;> rfl

def enumA : (Fin k ⊕ Fin D) ≃ A a R k D where
  toFun
    | .inl i => ⟨.chain i,trivial⟩
    | .inr i => ⟨.dot i,trivial⟩
  invFun
    | ⟨.chain i,_⟩ => .inl i
    | ⟨.dot i,_⟩ => .inr i
    | ⟨.sk _,h⟩ => False.elim h
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨_|_|_,h⟩ <;> first | rfl | exact False.elim h

@[simp] theorem outside_size : Fintype.card (A a R k D) = k+D := by
  rw [← Fintype.card_congr enumA]
  simp

theorem sk_size : (skeleton (A a R k D)).card = a+R+1 := by
  have e : skeleton (A a R k D) = univ.image V.sk := by
    ext x
    cases x <;> simp
  rw [e,card_image_of_injective _ (by intro x y; simp)]
  simp

def idx (x : A a R k D) : Option (Fin D) :=
  Sum.elim (fun _ => none) some (enumA.symm x)

abbrev index (a R k D : ℕ) := idx (a:=a) (R:=R) (k:=k) (D:=D)

theorem decomp (hp : 1 ≤ k) (kh : k ≤ h) : Decomposition (index a R k D) h := by
  constructor
  · intro i
    letI : DecidableEq (Option (Fin D)) := fun i j => Classical.propDecidable (i = j)
    cases i with
    | none =>
      let f := fun j : Fin k => (⟨V.chain j,trivial⟩ : A a R k D)
      have le : (univ.filter fun x => index a R k D x = none) ⊆ univ.image f := by
        intro x hx
        obtain ⟨j|j,rfl⟩ := enumA.surjective x
        · exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
        · exact False.elim (by have e : some j = none := (mem_filter.mp hx).2; cases e)
      exact ((card_le_card le).trans card_image_le).trans (by simpa using kh)
    | some i =>
      have le : (univ.filter fun x => index a R k D x = some i) ⊆
          {(⟨V.dot i,trivial⟩ : A a R k D)} := by
        intro x hx
        obtain ⟨j|j,rfl⟩ := enumA.surjective x
        · exact False.elim (by have e : none = some i := (mem_filter.mp hx).2; cases e)
        · have e : some j = some i := (mem_filter.mp hx).2
          cases Option.some.inj e
          exact mem_singleton_self _
      exact (card_le_card le).trans (by simpa using hp.trans kh)
  · intro x y
    obtain ⟨i|i,rfl⟩ := enumA.surjective x
    all_goals obtain ⟨j|j,rfl⟩ := enumA.surjective y
    · intro; rfl
    · exact fun h => False.elim h
    · exact fun h => False.elim h
    · change i = j → some i = some j
      exact congrArg some
  · intro x y z le _
    cases z with
    | sk j =>
      obtain ⟨i|i,rfl⟩ := enumA.surjective x <;> exact False.elim le
    | _ => trivial

def centre : V a R k D := .sk ⟨a,by omega⟩

def capTop (i : Fin (R+1)) : V a R k D := .sk ⟨a+i.val,by omega⟩
def tops (a R k D : ℕ) : Finset (V a R k D) := univ.image capTop

theorem in_tops (x : V a R k D) :
    x ∈ tops a R k D ↔ x ∉ A a R k D ∧ centre ≤ x := by
  cases x with
  | sk i =>
    change _ ↔ (¬False) ∧ a ≤ i.val
    constructor
    · intro h
      obtain ⟨j,_,e⟩ := mem_image.mp h
      have he : a+j.val = i.val := congrArg Fin.val (V.sk.inj e)
      exact ⟨not_false,by omega⟩
    · intro h
      exact mem_image.mpr ⟨⟨i.val-a,by omega⟩,mem_univ _,congrArg V.sk (Fin.ext (by dsimp;omega))⟩
  | _ => simp [tops,capTop]

theorem tops_size : (tops a R k D).card = R+1 := by
  have inj : Function.Injective (capTop (a:=a) (R:=R) (k:=k) (D:=D)) := by
    intro i j eq
    have l : a+i.val = a+j.val := congrArg Fin.val (V.sk.inj eq)
    exact Fin.ext (Nat.add_left_cancel l)
  rw [tops,card_image_of_injective _ inj]
  simp

theorem above (x : A a R k D) : centre ≤ x.val := by
  obtain ⟨i|i,rfl⟩ := enumA.surjective x <;> exact Nat.le_refl a

theorem bits {g : V a R k D → Cube n} (key : OnSkeleton (A a R k D) g)
    (j : Fin (a+R+1)) : j.val ≤ (g (.sk j)).card := by
  have st (i l : Fin (a+R+1)) (il : i < l) :
      (g (.sk i)).card < (g (.sk l)).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨key.2 (by simp) (by simp) il.le,
      fun e => il.ne (V.sk.inj (key.1 (by simp) (by simp) e))⟩)
  let f (i : Fin j.val) : Fin (g (.sk j)).card :=
    ⟨(g (.sk ⟨i.val,by omega⟩)).card,st _ _ i.isLt⟩
  have strict : StrictMono f := fun _ _ ij => st _ _ ij
  simpa using Fintype.card_le_of_injective f strict.injective


theorem real_obstruction (pk : 1 ≤ k) : a + k ≤ dim (V a R k D) := by
  obtain ⟨g,hg⟩ := dim_spec (P:=V a R k D)
  have st (x y) (le : x ≤ y) (ne : x ≠ y) : (g x).card < (g y).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hg.2 le,fun e => ne (hg.1 e)⟩)
  have ca : a ≤ (g centre).card :=
    bits (g:=g) ⟨fun _ _ _ _ => fun h => hg.1 h,fun _ _ _ _ => fun h => hg.2 h⟩
       ⟨a,by omega⟩
  have chain (j : ℕ) (hj : j < k) : a+j+1 ≤ (g (.chain ⟨j,hj⟩)).card := by
    induction j with
    | zero => exact lt_of_le_of_lt ca (st centre (.chain ⟨0,hj⟩) (Nat.le_refl a) (by simp [centre]))
    | succ j ih =>
      have ji : j < k := by omega
      have p := ih ji
      have q := st (.chain ⟨j,ji⟩) (.chain ⟨j+1,hj⟩) (Nat.le_succ j)
        (by simp [Fin.ext_iff])
      omega
  have e := (chain (k-1) (by omega)).trans (card_le_univ _)
  rw [Fintype.card_fin] at e
  omega

def plan (v : Cube (a+R)) : V a R k D → Cube (a+R)
  | .sk i => first _ i.val
  | _ => v

theorem first_order {r u v : ℕ} (h : u ≤ v) : first r u ⊆ first r v :=
  fun _ hi => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 h⟩

theorem plan_key : OnSkeleton (A a R k D) (plan ∅) := by
  constructor
  · intro x y hx hy e
    cases x <;> cases y <;> simp [plan] at hx hy e ⊢
    rename_i i j
    apply Fin.ext
    have c := congrArg Finset.card e
    rwa [card_first (by omega),card_first (by omega)] at c
  · intro x y hx hy le
    change rel x y at le
    cases x <;> cases y <;> simp [plan,rel] at hx hy le ⊢
    exact first_order le

def topLabels (a R : ℕ) := window (first (a+R) a) univ

theorem topLabels_card : (topLabels a R).card = 2^R := by
  rw [topLabels,card_window (subset_univ _),card_univ,Fintype.card_fin,
    card_first (by omega),Nat.add_sub_cancel_left]

theorem labels_occ :
    ∑ v ∈ topLabels a R, occupied (A a R k D) (plan ∅) v = ((R+1:ℕ) : ℝ) := by
  unfold occupied
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  have eq : (skeleton (A a R k D)).filter (fun x => plan ∅ x ∈ topLabels a R)
       = tops a R k D := by
    ext x
    rw [mem_filter,mem_sk,in_tops]
    cases x with
    | sk i =>
      change (¬False) ∧ first (a+R) i.val ∈ topLabels a R ↔ (¬False) ∧ a ≤ i.val
      simp only [topLabels,window,mem_filter,mem_univ,true_and,not_false_eq_true]
      constructor
      · intro h
        have c := card_le_card h.1
        rwa [card_first (by omega),card_first (by omega)] at c
      · exact fun h => ⟨first_order h,subset_univ _⟩
    | _ => simp
  rw [eq,tops_size]

theorem feasible (pk : 1 ≤ k) (count : k + D + (R+1) = 2^(b+R)) :
    ∃ w, Feasible (index a R k D) (plan ∅) w (2^b) := by
  have p : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
  apply slack_plan _ plan_key (topLabels a R) _ p _ _ (fun v => plan v)
  · intro v hv
    have inc : first (a+R) a ⊆ v := (mem_filter.mp hv).2.1
    constructor
    · intro x y le
      change rel x y at le
      cases x <;> cases y <;> simp [rel,plan] at le ⊢
      · exact first_order le
      · exact (first_order le).trans inc
      · exact (first_order le).trans inc
    · intro z hz
      cases z <;> simp [plan] at hz ⊢
  · intro v _ x
    obtain ⟨j|j,rfl⟩ := enumA.surjective x <;> rfl
  · rw [outside_size]
    exact_mod_cast (show 0 < k+D by omega)
  · rw [outside_size,labels_occ,topLabels_card,← Nat.cast_add,count,pow_add,mul_comm]
    norm_cast

theorem exact_opt (pk : 1 ≤ k) (count : k+D+(R+1) = 2^(b+R)) :
    rStar (index a R k D) = a+R ∧ Lambda (index a R k D) = (2:ℝ)^(a+R+b) := by
  have lower : (2:ℝ)^(a+R+b) ≤ Lambda (index a R k D) := by
    obtain ⟨r,_,g,w,L,hf,eq⟩ := attained (index a R k D)
    have bc : a ≤ (g centre).card := bits hf.key ⟨a,by omega⟩
    have lb := hf.cone_lower (u:=centre) (by simp [centre]) bc above
      (tops a R k D) (fun z hz => (in_tops z).mp hz)
    rw [tops_size,outside_size,add_comm (_:ℝ) _,← Nat.cast_add,count,Nat.cast_pow,
      Nat.cast_ofNat,← pow_add,show a+(b+R)=a+R+b by omega] at lb
    rw [eq]
    exact lb
  obtain ⟨w,hf⟩ := feasible (a:=a) pk count
  have len : a+R ≤ (skeleton (A a R k D)).card - 1 := by rw [sk_size];omega
  have upper := Lambda_le (index a R k D) (c:=(2:ℝ)^(a+R+b)) ⟨a+R,len,_,_,_,hf,pow_add _ _ _⟩
  have eq := le_antisymm upper lower
  refine ⟨rStar_eq _ ⟨len,_,_,_,hf,eq.trans (pow_add _ _ _)⟩ ?_,eq⟩
  rintro s ⟨_,g,w,L,hf,_⟩
  have p := (bits hf.key (Fin.last (a+R))).trans (card_le_univ _)
  simpa using p

end LargeBlock

