import OrdHeight

/-!
# Extremal constructions at prescribed size and height
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {N h n d e j a : ℕ}

/-- A positive sequence of length h with exact size n and both path costs. -/
def Build (h n d e : ℕ) := ∃ a : ℕ → ℕ, (∀ i < h, 0 < a i) ∧
    (∑ i ∈ range h, a i) = n ∧ run a h = (d,d+e)

theorem initial : Build 0 0 0 0 := ⟨fun _ => 0,by simp,by simp,rfl⟩

theorem Build.next {t u : ℕ} (b : Build h n d e) (p : 0 < a)
    (eq : step (d,d+e) a = (t,t+u)) : Build (h+1) (n+a) t u := by
  obtain ⟨f,l,s,r⟩ := b
  let g (i : ℕ) := if i = h then a else f i
  have same (i : ℕ) (lt : i < h) : g i = f i := if_neg lt.ne
  have runeq (k : ℕ) (le : k ≤ h) : run g k = run f k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [run,run,ih (by omega),same k le]
  have gh : g h = a := if_pos rfl
  refine ⟨g,?_,?_,?_⟩
  · intro i hi
    by_cases e : i = h
    · rw [e,gh]; exact p
    rw [same i (by omega)]
    exact l i (by omega)
  · rw [sum_range_succ,gh,← s,sum_congr (s₁ := range h) rfl (fun i hi => same i (mem_range.mp hi))]
  rw [run,runeq _ le_rfl,r,gh,eq]

theorem Build.units (b : Build h n d 1) (s : ℕ) :
    Build (h+s) (n+s) (d+s) 1 := by
  induction s with
  | zero => exact b
  | succ s ih => exact ih.next (a := 1) (by decide) (step_unit (by decide))

theorem Build.two (b : Build h n d 1) : Build (h+1) (n+2) (d+2) 0 := by
  exact b.next (a := 2) (by decide) (step_power (d := 1) (by decide) (by decide))

theorem one_start : Build 1 1 0 1 :=
  initial.next (a := 1) (by decide) (step_unit (by decide))

theorem two_start : Build 1 2 1 1 :=
  initial.next (a := 2) (by decide) (step_power (d := 1) (by decide) (by decide))

def Achieve (h n d : ℕ) := ∃ e, Build h n d e

theorem Achieve.blocks (b : Achieve h n d) (p : 1 ≤ j) (s : ℕ) :
    Achieve (h+s) (n+s*(2^j+1)) (d+s*(j+1)) := by
  induction s with
  | zero => simpa
  | succ s ih =>
    obtain ⟨e,v⟩ := ih
    have u : e ≤ 1 := by
      obtain ⟨f,_,_,e'⟩ := v
      have t := (run_ok f (h+s)).2
      rw [e'] at t
      dsimp at t
      omega
    have eq : ∃ a, step (d+s*(j+1),d+s*(j+1)+e) (2^j+1) =
        (d+s*(j+1)+(j+1),d+s*(j+1)+(j+1)+a) := by
      have pow : 2 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) p
      by_cases z : 2^j+1+1 = 2^bits (2^j+1)
      · exact ⟨e,by rw [step_almost u z,bits_succ]⟩
      have l : 2^j+1+2 ≤ 2^bits (2^j+1) := by
        rw [bits_succ,pow_succ] at *
        omega
      exact ⟨0,by rw [step_inside u l,bits_succ]; simp⟩
    obtain ⟨a,eq⟩ := eq
    rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc n,← Nat.add_assoc d]
    exact ⟨a,v.next (Nat.succ_pos _) eq⟩

theorem odd_head (s : ℕ) : Achieve (s+1) (s+2) (s+1) := by
  cases s with
  | zero => exact ⟨1,two_start⟩
  | succ s =>
    have b := (one_start.units s).two
    rw [Nat.add_comm 1 s,Nat.zero_add] at b
    exact ⟨0,b⟩

theorem even_head (s : ℕ) : Achieve (s+2) (s+4) (s+3) := by
  have b := (two_start.units s).two
  rw [Nat.add_comm 1 s,Nat.add_comm 2 s] at b
  exact ⟨0,b⟩

theorem achieve_small (l : h < N) (u : N < 3*h) :
    Achieve h N (h+(N-h)/2) := by
  by_cases odd : (N-h) % 2 = 1
  · let s := h-(N-h)/2-1
    have b := (odd_head s).blocks (j := 1) (by decide) ((N-h)/2)
    convert b using 1 <;> unfold s <;> omega
  let t := (N-h)/2-1
  let s := h-t-2
  have b := (even_head s).blocks (j := 1) (by decide) t
  convert b using 1 <;> unfold s t <;> omega

theorem achieve_large (ph : 0 < h) (u : 3*h ≤ N) :
    ∃ n ≤ N, Achieve h n (slope N h * h + (N-h)/2^slope N h) := by
  let j := slope N h
  let q := 2^j
  have v : 2^1 ≤ (N-h)/h := (Nat.le_div_iff_mul_le ph).mpr (by omega)
  have eq : j = Nat.log 2 ((N-h)/h) := max_eq_right (Nat.le_log_of_pow_le (by decide) v)
  have lj : 1 ≤ j := le_max_left _ _
  have qpos : 0 < q := Nat.pow_pos (by decide)
  have lower : h ≤ (N-h)/q := by
    rw [Nat.le_div_iff_mul_le qpos,Nat.mul_comm]
    apply (Nat.le_div_iff_mul_le ph).mp
    unfold q
    rw [eq]
    exact Nat.pow_log_le_self _ (by omega)
  have upper : (N-h)/q < 2*h := by
    rw [Nat.div_lt_iff_lt_mul qpos,show 2*h*q = 2^(j+1)*h by unfold q; rw [pow_succ]; ring]
    exact (Nat.div_lt_iff_lt_mul ph).mp (eq.symm ▸ Nat.lt_pow_succ_log_self (by decide) _)
  let t := (N-h)/q-h
  have vt : t ≤ h := by unfold t; omega
  have b := ((show Achieve 0 0 0 from ⟨0,initial⟩).blocks lj (h-t)).blocks
    (j := j+1) (by omega) t
  simp only [Nat.zero_add,pow_succ] at b
  have z : (h-t)*(j+1) + t*(j+1+1) = j*h + (N-h)/q := by
    calc
      _ = j*((h-t)+t) + ((h-t)+t) + t := by ring
      _ = j*h + (N-h)/q := by rw [Nat.sub_add_cancel vt]; unfold t; omega
  rw [z,Nat.sub_add_cancel vt] at b
  refine ⟨_,?_,b⟩
  change (h-t)*(q+1) + t*(q*2+1) ≤ N
  have n : ((N-h)/q)*q ≤ N-h := (Nat.le_div_iff_mul_le qpos).mp le_rfl
  calc
    _ = (((h-t)+t)+t)*q + ((h-t)+t) := by ring
    _ ≤ N := by
      rw [Nat.sub_add_cancel vt,show h+t=(N-h)/q by unfold t; omega]
      omega

#print axioms achieve_small
#print axioms achieve_large
end
end OrdRanks
