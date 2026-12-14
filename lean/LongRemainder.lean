import LongRectangle

/-! Align chain lengths modulo k inside each complete block of k rows. -/
namespace LongChains
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {k B A D : ℕ}

def slots (k D : ℕ) := (D-(k-1))/k

theorem slot_loss (hk : 0 < k) (D : ℕ) :
    D ≤ k*slots k D + (k-1) + (k-1) := by
  have a := Nat.div_add_mod (D-(k-1)) k
  have b := Nat.mod_lt (D-(k-1)) hk
  unfold slots
  omega

namespace Rectangle
def reflect (k c i : ℕ) := if i ≤ c then c-i else k+c-i

theorem reflect_spec {i c : ℕ} (hi : i < k) (hc : c < k) :
    reflect k c i < k ∧ reflect k c (reflect k c i) = i ∧
    (i + reflect k c i = c ∨ i + reflect k c i = k+c) := by
  unfold reflect
  split_ifs <;> omega

def reflectBlock (c : ℕ) (hc : c < k) (i : Fin B) : Fin B :=
  if h : i.val/k < B/k then
    ⟨k*(i.val/k) + reflect k c (i.val%k), by
      have z := (reflect_spec (Nat.mod_lt i.val (by omega)) hc).1
      have t := Nat.mul_le_mul_left k h
      rw [Nat.mul_succ] at t
      have := Nat.mul_div_le B k
      omega⟩
  else i

def perm (B : ℕ) (c : ℕ) (hc : c < k) : Equiv.Perm (Fin B) :=
  let f := reflectBlock (B:=B) c hc
  have inv : Function.Involutive f := by
    intro i
    have hk : 0 < k := by omega
    obtain ⟨z,e,_⟩ := reflect_spec (Nat.mod_lt i.val hk) hc
    by_cases h : i.val/k < B/k
    · have q : (f i).val/k = i.val/k := by
        simp only [f,reflectBlock,dif_pos h,Nat.mul_add_div hk,Nat.div_eq_of_lt z,add_zero]
      have rem : (f i).val%k = reflect k c (i.val%k) := by
        simp only [f,reflectBlock,dif_pos h,Nat.mul_add_mod,Nat.mod_eq_of_lt z]
      have h' : (f i).val/k < B/k := q ▸ h
      apply Fin.ext
      change (reflectBlock c hc (f i)).val = i.val
      rw [reflectBlock,dif_pos h']
      dsimp only
      rw [q,rem,e,Nat.div_add_mod]
    · have e : f i = i := dif_neg h
      rw [e,e]
  ⟨f,f,inv,inv⟩

def cutoff (k d : ℕ) := k-1-d%k
theorem cutoff_lt (hk : 0 < k) (d : ℕ) : cutoff k d < k := by unfold cutoff; omega

def aligned (A B : ℕ) (hk : 0 < k) := perm B _ (cutoff_lt hk (A-B+1))

theorem complete (A : ℕ) (hk : 0 < k) (i : Fin B) (hi : i.val/k < B/k) :
    length (aligned A B hk) A i =
      k * slots k (length (aligned A B hk) A i) + (k-1) := by
  let d := A-B+1
  let c := cutoff k d
  have e : (aligned A B hk i).val = k*(i.val/k) + reflect k c (i.val%k) := by
    change (reflectBlock c (cutoff_lt hk d) i).val = _
    rw [reflectBlock,dif_pos hi]
  have t := (reflect_spec (Nat.mod_lt i.val hk) (cutoff_lt hk d)).2.2
  have eq : d%k+c = k-1 := by
    have := Nat.mod_lt d hk
    unfold c cutoff
    omega
  have good : ∃ q, length (aligned A B hk) A i = k*q + (k-1) := by
    change ∃ q, d + i.val + (aligned A B hk i).val = k*q + (k-1)
    rw [e]
    have a := Nat.div_add_mod d k
    have b := Nat.div_add_mod i.val k
    change i.val%k + reflect k c (i.val%k) = c ∨ i.val%k + reflect k c (i.val%k) = k+c at t
    rcases t with h|h
    · exact ⟨d/k+i.val/k+i.val/k,by rw [mul_add,mul_add]; omega⟩
    · exact ⟨d/k+i.val/k+i.val/k+1,by rw [mul_add,mul_add,mul_add,mul_one]; omega⟩
  obtain ⟨q,eq⟩ := good
  rw [eq,slots,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hk]

theorem last_block (B : ℕ) (hk : 0 < k) :
    (univ.filter fun i : Fin B => ¬ i.val/k < B/k).card ≤ k-1 := by
  let f := fun i : Fin B => i.val-k*(B/k)
  have lower (i : Fin B) (hi : ¬ i.val/k < B/k) : k*(B/k) ≤ i.val :=
    (Nat.mul_le_mul_left _ (le_of_not_gt hi)).trans (Nat.mul_div_le _ _)
  rw [←card_range (k-1)]
  apply card_le_card_of_injOn f
  · intro i hi
    have a := lower i (mem_filter.mp hi).2
    have b := Nat.mod_lt B hk
    have c := Nat.div_add_mod B k
    unfold f
    rw [mem_range]
    omega
  · intro i hi j hj e
    have a := lower i (mem_filter.mp hi).2
    have b := lower j (mem_filter.mp hj).2
    unfold f at e
    exact Fin.ext (by omega)

/-- A single rectangle costs at most (k-1)² beyond the main loss. -/
theorem slot_bound (ab : B ≤ A) (hk : 0 < k) :
    A*B ≤ k * ∑ j, slots k (length (aligned A B hk) A j) + (k-1)*B + (k-1)^2 := by
  let L := length (aligned A B hk) A
  have row (i : Fin B) : L i ≤ k*slots k (L i)+(k-1)+
      (if ¬ i.val/k < B/k then k-1 else 0) := by
    by_cases hi : i.val/k < B/k
    · rw [if_neg (not_not.mpr hi),add_zero]
      exact (complete A hk i hi).le
    · rw [if_pos hi]
      exact slot_loss hk _
  have s := sum_le_sum (s:=univ) (fun i _ => row i)
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,smul_eq_mul,←mul_sum,mul_comm B] at s
  unfold L at s
  rw [size _ ab] at s
  exact s.trans (Nat.add_le_add_left (by rw [sq]; exact Nat.mul_le_mul_right _ (last_block B hk)) _)

#print axioms slot_bound
end Rectangle
end
end LongChains
