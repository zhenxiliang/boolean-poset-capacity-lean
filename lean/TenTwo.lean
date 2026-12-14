import TenLocal
import TenMix
open BooleanExtensions Finset Blocks
open scoped Classical
noncomputable section
namespace Boxes
set_option maxHeartbeats 1300000
variable {M b r : ℕ}

structure Q (M b : ℕ) where
  block : Fin M
  pt : Pair b
deriving DecidableEq

def enumQ : Fin M × Pair b ≃ Q M b where
  toFun x := ⟨x.1,x.2⟩
  invFun x := (x.block,x.pt)
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Q M b) := Fintype.ofEquiv _ enumQ

theorem card_Q : Fintype.card (Q M b) = 2*b*M := by
  rw [← Fintype.card_congr enumQ]
  simp [Pair,mul_comm]

instance : PartialOrder (Q M b) where
  le x y := x.block = y.block ∧ (x = y ∨ (x.pt.1 = false ∧ y.pt.1 = true))
  le_refl x := ⟨rfl,Or.inl rfl⟩
  le_antisymm := by
    rintro x y ⟨_,e|e⟩ ⟨_,f|f⟩
    · exact e
    · exact e
    · exact f.symm
    · cases e.1.symm.trans f.2
  le_trans := by
    rintro x y z ⟨e,rfl|⟨u,v⟩⟩ ⟨f,rfl|⟨p,q⟩⟩
    · exact ⟨rfl,Or.inl rfl⟩
    · exact ⟨f,.inr ⟨p,q⟩⟩
    · exact ⟨e,.inr ⟨u,v⟩⟩
    · exact ⟨e.trans f,.inr ⟨u,q⟩⟩

theorem clean (A : Set (Q M b)) (x y : A) (z : Q M b)
    (xz : x.val ≤ z) (zy : z ≤ y.val) : z ∈ A := by
  rcases xz.2 with e|e
  · exact e ▸ x.property
  rcases zy.2 with f|f
  · rw [f];exact y.property
  cases e.2.symm.trans f.1

def marks (A : Set (Q M b)) (i : Fin M) : Finset (Pair b) :=
  univ.filter fun x => Q.mk i x ∉ A

def hit (A : Set (Q M b)) := (skeleton A).image Q.block

theorem marked {A : Set (Q M b)} {x : Q M b} (hx : x ∉ A) : x.block ∈ hit A :=
  mem_image.mpr ⟨x,(mem_sk _ _).mpr hx,rfl⟩

theorem hit_iff {A : Set (Q M b)} {i : Fin M} :
    i ∈ hit A ↔ 0 < (marks A i).card := by
  rw [hit,mem_image,card_pos]
  constructor
  · rintro ⟨⟨u,x⟩,h,rfl⟩
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_sk _ _).mp h⟩⟩
  · rintro ⟨x,h⟩
    exact ⟨⟨i,x⟩,(mem_sk _ _).mpr (mem_filter.mp h).2,rfl⟩

theorem marks_sum (A : Set (Q M b)) :
    ∑ i, (marks A i).card = (skeleton A).card := by
  have c (i : Fin M) : (marks A i).card =
      ((skeleton A).filter (fun x => x.block = i)).card := by
    apply card_bij (fun x _ => Q.mk i x)
    · intro x hx
      exact mem_filter.mpr ⟨(mem_sk _ _).mpr (mem_filter.mp hx).2,rfl⟩
    · exact fun _ _ _ _ e => congrArg Q.pt e
    · rintro ⟨j,x⟩ h
      obtain ⟨hx,e⟩ := mem_filter.mp h
      change j = i at e
      subst j
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_sk _ _).mp hx⟩,rfl⟩
  simp only [c]
  rw [sum_card_fiberwise_eq_card_filter _ univ Q.block]
  simp

def D (b : ℕ) := Nat.clog 2 b
def width (A : Set (Q M b)) (i : Fin M) := min (D b) (D (marks A i).card)
def bits (A : Set (Q M b)) (i : Fin M) := dimLocal (D b) (width A i)
def length (M b : ℕ) := Nat.log 2 (2*b*M)

theorem close (n) (hn : 1 ≤ n) : 2^D n ≤ 2*n := by
  by_cases e : n = 1
  · subst n;simp [D]
  have l := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < n by omega)
  have p := Nat.clog_pos (by decide : 1 < 2) (show 2 ≤ n by omega)
  have f : D n = (Nat.clog 2 n).pred + 1 := by unfold D; rw [Nat.pred_eq_sub_one];omega
  rw [f,pow_succ]
  omega

theorem packed (A : Set (Q M b)) (pb : 1 ≤ b) (sm : 16*(skeleton A).card ≤ M) :
    ∑ i ∈ hit A, 2^bits A i ≤ 2^length M b := by
  have each (i) (hi : i ∈ hit A) : 2^bits A i ≤ 16*b*(marks A i).card := by
    have h := close b pb
    have l := close _ (hit_iff.mp hi)
    have wd : width A i ≤ D b := min_le_left _ _
    have le : 2^width A i ≤ 2*(marks A i).card :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)).trans l
    have e : bits A i = 2+D b+width A i := by unfold bits dimLocal;omega
    rw [e,pow_add,pow_add]
    nlinarith [Nat.mul_le_mul h le]
  have step := (sum_le_sum each).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega))
  rw [← mul_sum,marks_sum] at step
  have z := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*b*M)
  rw [pow_succ] at z
  unfold length
  nlinarith [Nat.mul_le_mul_left b sm]

structure Partial (A : Set (Q M b)) (r : ℕ) where
  f : Cube (D b) → Q M b → Cube r
  code : Cube (D b) → Q M b → Cube (D b)
  ord : ∀ z x y, x.block ∈ hit A → x ≤ y → f z x ⊆ f z y
  fixed : ∀ z x, x ∉ A → f z x = f ∅ x
  sep : ∀ x y, x ∉ A → y ∉ A → f ∅ x = f ∅ y → x = y
  fibre : ∀ z x w y, x.block ∈ hit A → y.block ∈ hit A →
    f z x = f w y → code z x = code w y → z = w ∧ x = y

theorem partial_plan (A : Set (Q M b)) (pb : 1 ≤ b) (sm : 16*(skeleton A).card ≤ M) :
    Nonempty (Partial A (length M b)) := by
  let r := length M b
  have budget := packed A pb sm
  obtain ⟨a,dis⟩ := pack (bits A) (hit A) budget
  have le (i) (hi : i ∈ hit A) : bits A i ≤ r := by
    have z := (single_le_sum (f:=fun j => 2^bits A j) (fun _ _ => Nat.zero_le _) hi).trans budget
    exact le_of_not_gt fun lt => not_lt_of_ge z (Nat.pow_lt_pow_right (by decide : 1 < 2) lt)
  have loc (i) : Nonempty (Local (marks A i) (D b) (bits A i)) := by
    apply local_exists _ (Nat.le_pow_clog (by decide) _) (min_le_left _ _)
    rcases min_choice (D b) (D (marks A i).card) with e|e
    · exact .inl e
    · right
      change (marks A i).card ≤ 2^(min (D b) (D (marks A i).card))
      rw [e];exact Nat.le_pow_clog (by decide) _
  let u i := Classical.choice (loc i)
  let f (z) (x : Q M b) : Cube r := if h : x.block ∈ hit A then
      inset (a x.block) (le _ h) ((u x.block).f z x.pt) else ∅
  let code (z) (x : Q M b) := (u x.block).code z x.pt
  have same (z x w y) (hx : x.block ∈ hit A) (hy : y.block ∈ hit A)
      (eq : f z x = f w y) : x.block = y.block := by
    dsimp only [f] at eq
    rw [dif_pos hx,dif_pos hy] at eq
    exact dis _ hx _ hy _ (inset_in _ _ _) (eq.symm ▸ inset_in _ _ _)
  refine ⟨f,code,?_,?_,?_,?_⟩
  · rintro z ⟨i,s,l⟩ ⟨j,t,n⟩ hi ⟨e,eq|⟨p,q⟩⟩
    · rw [eq]
    · change i = j at e
      change s = false at p
      change t = true at q
      subst j s t
      dsimp only [f]
      rw [dif_pos hi,dif_pos hi]
      exact inset_mono _ _ ((u i).ord _ _ _)
  · intro z x hx
    have m : x.pt ∈ marks A x.block := mem_filter.mpr ⟨mem_univ _,hx⟩
    simp only [f,dif_pos (marked hx),(u x.block).fixed _ m z]
  · rintro ⟨i,x⟩ ⟨j,y⟩ hx hy eq
    have e : i = j := same _ _ _ _ (marked hx) (marked hy) eq
    subst j
    dsimp only [f] at eq
    rw [dif_pos (marked hx),dif_pos (marked hy)] at eq
    exact congrArg (Q.mk i) ((u i).sep x (mem_filter.mpr ⟨mem_univ _,hx⟩) y
      (mem_filter.mpr ⟨mem_univ _,hy⟩) (inset_inj _ _ eq))
  · rintro z ⟨i,x⟩ w ⟨j,y⟩ hx hy eq c
    have e : i = j := same _ _ _ _ hx hy eq
    subst j
    dsimp only [f] at eq
    rw [dif_pos hx,dif_pos hy] at eq
    obtain ⟨p,q⟩ := (u i).fibre _ _ _ _ (inset_inj _ _ eq) c
    exact ⟨p,congrArg (Q.mk i) q⟩

end Boxes
