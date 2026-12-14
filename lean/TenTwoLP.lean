import TenTwo
open BooleanExtensions Finset Blocks
open scoped Classical
noncomputable section
namespace Boxes
set_option maxHeartbeats 1500000
variable {M b r : ℕ} {A : Set (Q M b)}

def touched (A : Set (Q M b)) := univ.filter fun x : Q M b => x.block ∈ hit A
def rest (A : Set (Q M b)) := univ.filter fun x : Q M b => x.block ∉ hit A

namespace Partial
variable (B : Partial A r)

def left (B : Partial A r) (v : Cube r) (z : Cube (D b)) : ℝ :=
  ((touched A).filter fun x => B.f z x = v).card

def used (B : Partial A r) (v : Cube r) : ℝ := ∑ z, B.left v z / 2^D b

theorem used_le (v : Cube r) : B.used v ≤ 1 := by
  let U := univ.filter fun p : Cube (D b) × Q M b =>
      p.2.block ∈ hit A ∧ B.f p.1 p.2 = v
  have bound : U.card ≤ 2^D b := by
    let g (p : Cube (D b) × Q M b) := B.code p.1 p.2
    have inj : Set.InjOn g U := by
      intro p hp q hq e
      obtain ⟨_,a,c⟩ := mem_filter.mp hp
      obtain ⟨_,d,h⟩ := mem_filter.mp hq
      have l := B.fibre _ _ _ _ a d (c.trans h.symm) e
      exact Prod.ext l.1 l.2
    have bnd := card_le_univ (U.image g)
    rwa [card_image_of_injOn inj,Fintype.card_finset,Fintype.card_fin] at bnd
  have eq : ∑ z, B.left v z = (U.card : ℝ) := by
    unfold left
    rw [← Nat.cast_sum]
    simp only [U,touched,filter_filter,card_filter,Fintype.sum_prod_type]
  rw [used,← sum_div,eq,div_le_one (by positivity)]
  exact_mod_cast bound

theorem used_sum : ∑ v, B.used v = ((touched A).card : ℝ) := by
  have e z : ∑ v, B.left v z = ((touched A).card : ℝ) := by
    unfold left
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter _ univ (B.f z)]
    simp
  unfold used
  rw [sum_comm]
  simp only [← sum_div,e,sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

def give (z : Cube (D b) × Cube r) (x : Q M b) :=
  if x.block ∈ hit A then B.f z.1 x else z.2

theorem monotone (z : Cube (D b) × Cube r) : Monotone (B.give z) := by
  intro x y e
  unfold give
  rw [← e.1]
  split
  · exact B.ord _ _ _ (by assumption) e
  · exact le_rfl

theorem give_count (v : Cube r) (z : Cube (D b)) (u : Cube r) :
    countAll (B.give (z,u)) v = B.left v z + (if u=v then ((rest A).card:ℝ) else 0) := by
  let T := univ.filter fun x => B.give (z,u) x = v
  have a : T.filter (fun x => x.block ∈ hit A) = (touched A).filter (fun x => B.f z x = v) := by
    ext x
    by_cases h : x.block ∈ hit A <;> simp [T,give,touched,h]
  have b' : T.filter (fun x => x.block ∉ hit A) = if u=v then rest A else ∅ := by
    ext x
    by_cases h : x.block ∈ hit A <;> by_cases e : u=v <;> simp [T,give,rest,h,e]
  have c := filter_card_add_filter_neg_card_eq_card (s:=T) (fun x => x.block ∈ hit A)
  rw [a,b'] at c
  change (T.card : ℝ) = _
  rw [← c]
  split_ifs <;> simp [left]

include B in
theorem bound {I : Type} [Fintype I] (idx : A → I)
    (R : 0 < (rest A).card) (V : 2^r ≤ Fintype.card (Q M b)) :
    Lambda idx ≤ Fintype.card (Q M b) := by
  let N := (Fintype.card (Q M b):ℝ)
  let C := ((rest A).card:ℝ)
  let L := N/2^r
  have cp : 0 < C := Nat.cast_pos.mpr R
  have l : 1 ≤ L := (one_le_div (by positivity)).mpr (by unfold N;exact_mod_cast V)
  have e : ((touched A).card:ℝ) + C = N := by
    unfold C N
    rw [← Nat.cast_add]
    exact congrArg Nat.cast ((filter_card_add_filter_neg_card_eq_card
      (s:=univ) (fun x : Q M b => x.block ∈ hit A)).trans card_univ)
  let p (v : Cube r) := (L-B.used v)/C
  have pos v : 0 ≤ p v := div_nonneg (sub_nonneg.mpr ((B.used_le _).trans l)) cp.le
  have one : ∑ v, p v = 1 := by
    unfold p
    rw [← sum_div,sum_sub_distrib,used_sum,sum_const,nsmul_eq_mul,card_univ,
      Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    have z : 2^r * L = N := mul_div_cancel₀ _ (by positivity)
    rw [z,← e,add_sub_cancel_left,div_self cp.ne']
  let q (z : Cube (D b) × Cube r) := p z.2 / 2^D b
  have tot : ∑ z, q z = 1 := by
    simp only [Fintype.sum_prod_type,q,← sum_div,one,sum_const,nsmul_eq_mul,card_univ,
      Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  have lim (v) : ∑ z, q z * countAll (B.give z) v ≤ L := by
    let K := (2:ℝ)^D b
    have kp : 0 < K := by unfold K;positivity
    have part (z : Cube (D b)) :
        ∑ u, q (z,u) * countAll (B.give (z,u)) v =
          B.left v z / K + p v * C / K := by
      simp only [q,B.give_count,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',
        mem_univ,ite_true,← sum_mul,← sum_div,one]
      change 1/K * B.left v z + p v/K * C = _
      ring
    rw [Fintype.sum_prod_type]
    simp only [part,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
      Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    change B.used v + K * (p v * C / K) ≤ L
    rw [mul_div_cancel₀ _ kp.ne',show p v * C = L-B.used v from div_mul_cancel₀ _ cp.ne']
    linarith
  have key : OnSkeleton A (B.f ∅) := by
    refine ⟨fun x y => B.sep x y,fun _ _ hx _ e => B.ord _ _ _ (marked hx) e⟩
  have out := mixture_bound idx _ key q
    (fun z => div_nonneg (pos _) (by positivity)) tot B.give B.monotone
    (fun z x h => by rw [give,if_pos (marked h),B.fixed _ _ h]) lim
  exact out.trans_eq (mul_div_cancel₀ _ (by positivity))
end Partial

theorem every_skeleton {I : Type} [Fintype I] (idx : A → I)
    (pm : 1 ≤ M) (pb : 1 ≤ b) (sm : 16*(skeleton A).card ≤ M) :
    Lambda idx = (2:ℝ)*b*M := by
  obtain ⟨B⟩ := partial_plan A pb sm
  have V : 2^length M b ≤ Fintype.card (Q M b) := by
    rw [card_Q]
    exact Nat.pow_log_le_self 2 (by positivity)
  have h : (hit A).card ≤ (skeleton A).card := card_image_le
  obtain ⟨i,_,hi⟩ := exists_mem_not_mem_of_card_lt_card
    (show (hit A).card < (univ:Finset (Fin M)).card by rw [card_univ,Fintype.card_fin];omega)
  have p : 0 < (rest A).card := card_pos.mpr
    ⟨⟨i,false,⟨0,pb⟩⟩,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have e := le_antisymm (B.bound idx p V) (sandwich idx).1
  rw [e,card_Q]
  push_cast
  rfl

#print axioms every_skeleton
end Boxes
