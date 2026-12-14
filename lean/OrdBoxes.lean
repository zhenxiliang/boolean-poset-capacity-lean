import OrdAmplify
import TenCopyLimit
import TenTwoLP

/-!
# Independent height-two tests, including the exact cost of one box
-/
namespace OrdRanks.BoxesGap
open BooleanExtensions Finset Boxes
open scoped Classical
noncomputable section
variable {M b k : ℕ}

def level (u : Bool) : Fin 2 := if u then 1 else 0

theorem single_K (b : ℕ) :
    dim (Q 1 b) = dim (K (fun _ : Fin 2 => b)) := by
  let f : Q 1 b → K (fun _ : Fin 2 => b) := fun x => ⟨level x.pt.1,x.pt.2⟩
  let g : K (fun _ : Fin 2 => b) → Q 1 b := fun x => ⟨0,decide (x.level.val = 1),x.key⟩
  have fg (x : K (fun _ : Fin 2 => b)) : f (g x) = x := by
    obtain ⟨i,k⟩ := x
    have eq : level (decide (i.val = 1)) = i := by
      by_cases l : i.val = 1
      · simp [l,level]; exact Fin.ext l.symm
      simp [l,level]; exact Fin.ext (by simp only [Fin.val_zero]; omega)
    change (⟨level (decide (i.val = 1)),k⟩ : K (fun _ : Fin 2 => b)) = ⟨i,k⟩
    rw [eq]
  have gf (x : Q 1 b) : g (f x) = x := by
    obtain ⟨i,u,k⟩ := x
    rw [Fin.eq_zero i]
    cases u <;> rfl
  apply le_antisymm
  · apply into_dim
    refine ⟨f,Function.LeftInverse.injective gf,?_⟩
    rintro x y ⟨_,e|⟨p,q⟩⟩
    · rw [e]
    exact .inr (show level x.pt.1 < level y.pt.1 by rw [p,q]; decide)
  apply into_dim
  refine ⟨g,Function.LeftInverse.injective fg,?_⟩
  intro x y l
  rcases l.eq_or_lt with rfl|lt
  · exact le_rfl
  have h := K_lt.mp lt
  exact ⟨rfl,Or.inr ⟨decide_eq_false (by omega : x.level.val ≠ 1),
    decide_eq_true (by omega : y.level.val = 1)⟩⟩

theorem single_dim (p : 1 ≤ b) :
    dim (Q 1 b) = 2*Boxes.D b + if b = 2^Boxes.D b then 1 else 0 := by
  have l : OrdRanks.bits b ≤ OrdRanks.bits (b+1) := Nat.clog_mono_right _ (by omega)
  have u : OrdRanks.bits (b+1) ≤ OrdRanks.bits (b+2) := Nat.clog_mono_right _ (by omega)
  have one : run (fun _ => b) 1 = (OrdRanks.bits b,OrdRanks.bits (b+1)) := by
    simp [run,step,min_eq_left l,min_eq_left u]
  rw [single_K,dim_K (fun _ => p),D_run (fun _ => b),run,one]
  change min (OrdRanks.bits (b+1) + OrdRanks.bits b)
      (OrdRanks.bits b + OrdRanks.bits (b+1)) =
      2*OrdRanks.bits b + if b = 2^OrdRanks.bits b then 1 else 0
  split
  · rename_i e
    have a : OrdRanks.bits (b+1) = OrdRanks.bits b + 1 := by
      conv_lhs => rw [e]
      rw [bits_succ]
    omega
  · have x : b ≤ 2^OrdRanks.bits b := Nat.le_pow_clog (by decide) _
    rw [bits_flat (show b ≤ b+1 by omega) (by omega)]
    omega

def Connected (A : Set (Q M b)) :=
  ∀ x y : A, Relation.ReflTransGen (fun u v : A => u ≤ v ∨ v ≤ u) x y

theorem component_bound {A : Set (Q M b)} (c : Connected A) :
    dim A ≤ dim (Q 1 b) := by
  have same (x y : A) : x.val.block = y.val.block := by
    have h := c x y
    induction h with
    | refl => rfl
    | tail h e ih =>
      exact ih.trans (e.elim (fun l => l.1) (fun l => l.1.symm))
  let f : A → Q 1 b := fun x => ⟨0,x.val.pt⟩
  apply into_dim
  refine ⟨f,?_,?_⟩
  · intro x y e
    have a := same x y
    have t : x.val.pt = y.val.pt := congrArg (@Q.pt 1 b) e
    apply Subtype.ext
    exact congrArg₂ Q.mk a t
  intro x y h
  refine ⟨rfl,?_⟩
  rcases (show x.val ≤ y.val from h).2 with e|l
  · exact .inl (congrArg f (Subtype.ext e))
  exact .inr l

theorem cone_bound (x : Q M b) (A : Finset (Q M b)) (c : ∀ y ∈ A, x ≤ y ∨ y ≤ x) :
    A.card ≤ 2*b := by
  have le : A.card ≤ (univ : Finset (Boxes.Pair b)).card := by
    apply card_le_card_of_injOn Q.pt (fun _ _ => mem_univ _)
    intro y hy z hz eq
    have h (v : Q M b) (hv : v ∈ A) : x.block = v.block :=
      (c v hv).elim (fun l => l.1) (fun l => l.1.symm)
    exact congrArg₂ Q.mk ((h y hy).symm.trans (h z hz)) eq
  simpa [Boxes.Pair] using le

def BothCones (t : Q M b → Fin (k+1)) := ∀ x,
   (univ.filter (fun y => y ≤ x)).card ≤ 2^(t x).val ∧
   (univ.filter (fun y => x ≤ y)).card ≤ 2^(k-(t x).val)

theorem middle_size (p : 0 < k) (v : 2*(2*k+1)*(2*b*M) ≤ 2^(2*k)) :
    2*b*M ≤ (2*k).choose k ∧ 2*b*M ≤ (2*k).choose (k+1) := by
  have cap : 2^(2*k) ≤ (2*k+1)*(2*k).choose k := by
    rw [← Nat.sum_range_choose]
    have h := sum_le_sum (s := range (2*k+1)) (fun i _ => Nat.choose_le_middle i (2*k))
    simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using h
  have c : 2*(2*b*M) ≤ (2*k).choose k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k+1 by omega)
    rw [show (2*k+1)*(2*(2*b*M)) = 2*(2*k+1)*(2*b*M) by ring]
    exact v.trans cap
  refine ⟨by omega,?_⟩
  have a := Nat.choose_succ_right_eq (2*k) k
  rw [show 2*k-k=k by omega] at a
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
  rw [a]
  nlinarith [Nat.mul_le_mul_right k c, Nat.mul_le_mul_left (2*b*M) p]

def testRank (p : 0 < k) (x : Q M b) : Fin (2*k+1) :=
  if x.pt.1 then ⟨k+1,by omega⟩ else ⟨k,by omega⟩

theorem rank_cones (p : 0 < k) (v : 2*(2*k+1)*(2*b*M) ≤ 2^(2*k)) (c : 4*b ≤ 2^k) :
    FitsRanks (testRank (M := M) (b := b) p) (bin (2*k)) ∧
      BothCones (testRank (M := M) (b := b) p) := by
  have h : 2*b ≤ 2^(k-1) := by
    have e : 2^k = 2^(k-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel p]
    omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y l
    obtain ⟨r,s⟩ := l.le.2.resolve_left l.ne
    simp [testRank,r,s,Fin.lt_def]
  · intro i
    obtain ⟨l,u⟩ := middle_size p v
    by_cases z : (univ.filter (fun x : Q M b => testRank p x = i)).Nonempty
    · apply (card_le_univ _).trans
      rw [card_Q]
      obtain ⟨x,hx⟩ := z
      rw [← (mem_filter.mp hx).2,bin,testRank]
      split
      · exact u
      exact l
    rw [count,not_nonempty_iff_eq_empty.mp z]
    exact Nat.zero_le _
  intro x
  have z : k-1 ≤ (testRank p x).val ∧ k-1 ≤ 2*k-(testRank p x).val := by
    unfold testRank
    split <;> simp only <;> omega
  exact ⟨(cone_bound x _ (fun _ hy => .inr (mem_filter.mp hy).2)).trans
      (h.trans (Nat.pow_le_pow_right (by decide) z.1)),
    (cone_bound x _ (fun _ hy => .inl (mem_filter.mp hy).2)).trans
      (h.trans (Nat.pow_le_pow_right (by decide) z.2))⟩

#print axioms single_dim
#print axioms rank_cones
end
end OrdRanks.BoxesGap
