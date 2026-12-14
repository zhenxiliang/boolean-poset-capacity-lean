import OrdCompress
import Mathlib.Tactic.Ring

/-!
# The height-only upper bound

Writing j=k-1 changes the expression with the signed floor in (9)
to j h + (N-h) / 2^j, using only natural-number arithmetic.
-/
namespace OrdRanks
open Finset BooleanExtensions
variable {N h j a d t e : ℕ}

theorem power_line (j d : ℕ) : 2^j * (d+1) ≤ 2^d + 2^j * j := by
  by_cases l : d < j
  · exact (Nat.mul_le_mul_left _ l).trans (Nat.le_add_left _ _)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt l)
  have b := Nat.mul_le_mul_left (2^j) (show w+1 ≤ 2^w from Nat.lt_two_pow_self)
  rw [pow_add,Nat.add_assoc,Nat.mul_add,Nat.add_comm]
  exact Nat.add_le_add_right b _

/-- The local charge inequality (10), with the two phase differences
written by clearing subtractions on both sides. -/
theorem charge (p : 0 < a) (u : e ≤ 1) (s : 1 ≤ j) :
    let y := step (t,t+e) a
    2^j * y.1 + 1 + y.2 ≤ 2^j * t + a + 2^j * j + e + y.1 := by
  have q : 2 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) s
  have qj : 2^j ≤ 2^j * j := by simpa using Nat.mul_le_mul_left (2^j) s
  by_cases eq : a = 1
  · subst a
    rw [step_unit u]
    rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl <;>
      simp only [Nat.mul_add,mul_one,mul_zero] <;> omega
  have big : 0 < bits a := Nat.clog_pos (by decide) (by omega)
  by_cases pow : a = 2^bits a
  · have y : step (t,t+e) a = (t+bits a+e,t+bits a+1) := by
      conv_lhs => rhs; rw [pow]
      exact step_power u big
    rw [y]
    have k := power_line j (bits a)
    rw [Nat.mul_add,mul_one,←pow] at k
    rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl <;>
      simp only [Nat.mul_add,mul_one,mul_zero] <;> omega
  have line : 2^j * bits a + 1 ≤ a + 2^j*j := by
    have k := power_line j (bits a-1)
    rw [Nat.sub_add_cancel big] at k
    have : 2^(bits a-1) < a := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega)
    omega
  by_cases al : a+1 = 2^bits a
  · rw [step_almost u al]
    simp only [Nat.mul_add]
    omega
  have b : a ≤ 2^bits a := Nat.le_pow_clog (by decide) _
  rw [step_inside (a := a) u (by omega)]
  simp only [Nat.mul_add]
  omega

theorem path_charge (a : ℕ → ℕ) (s : 1 ≤ j) (p : ∀ i < h, 0 < a i) :
    2^j * (run a h).1 + h + (run a h).2 ≤
      (∑ i ∈ range h, a i) + h * (2^j * j) + (run a h).1 := by
  induction h with
  | zero => simp [run]
  | succ h ih =>
    obtain ⟨t,e,u,r⟩ := run_state a h
    have c := charge (t := t) (p h (by omega)) u s
    have b := ih (fun i l => p i (by omega))
    rw [r] at b
    rw [run,r,sum_range_succ,Nat.succ_mul]
    dsimp only at c b
    omega

def slope (N h : ℕ) := max 1 (Nat.log 2 ((N-h)/h))
def F (N h : ℕ) :=
  if N = h then h-1 else slope N h * h + (N-h)/2^slope N h

theorem height_D_le (a : Fin h → ℕ) (p : ∀ i, 0 < a i) (n : ∑ i, a i = N) :
    D a ≤ F N h := by
  unfold F
  split
  · rename_i eq
    have b := dim_lt_size (K a)
    rwa [dim_K p,card_K,n,eq] at b
  let j := slope N h
  have b : 1 ≤ j := le_max_left _ _
  have c := path_charge (h := h) (series a) b (fun i hi => by
    rw [series,dif_pos hi]
    exact p _)
  have l := (run_ok (series a) h).1
  have r : ∑ i ∈ range h, series a i = N := (sum_fin_eq_sum_range a).symm.trans n
  rw [r,show h * (2^j*j) = (j*h)*2^j by ring] at c
  rw [D_series]
  change _ ≤ j*h + (N-h)/2^j
  have q : 0 < 2^j := Nat.pow_pos (by decide)
  suffices (run (series a) h).1 - j*h ≤ (N-h)/2^j by omega
  rw [Nat.le_div_iff_mul_le q,Nat.mul_comm,Nat.mul_sub_left_distrib,
    Nat.mul_comm (2^j) (j*h)]
  omega

variable {P : Type} [PartialOrder P] [Fintype P]

/- A chain below x of length k can be extended by x. -/
omit [Fintype P] in
theorem append_chain {x : P} {f : Fin h → P} (hf : StrictMono f) (b : ∀ i, f i < x) :
    ∃ g : Fin (h+1) → P, StrictMono g ∧ ∀ i, g i ≤ x := by
  let g : Fin (h+1) → P := fun i => if l : i.val < h then f ⟨i.val,l⟩ else x
  refine ⟨g,?_,?_⟩
  · intro i j l
    unfold g
    split <;> split
    · exact hf l
    · exact b _
    · omega
    · omega
  intro i
  unfold g
  split
  · exact (b _).le
  exact le_rfl

omit [Fintype P] in
theorem height_rank (c : ¬HasChain P (h+1)) :
    ∃ t : P → Fin h, StrictMono t := by
  classical
  let below (x : P) (k : ℕ) := ∃ f : Fin k → P, StrictMono f ∧ ∀ i, f i < x
  have no (x : P) : ¬below x h := by
    rintro ⟨f,hf,b⟩
    obtain ⟨g,hg,_⟩ := append_chain hf b
    exact c ⟨g,hg⟩
  have base (x : P) : below x 0 := ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  let S (x : P) := (range h).filter (below x)
  have ne (x : P) : (S x).Nonempty := by
    have l : 0 < h := Nat.pos_of_ne_zero (fun e => no x (e.symm ▸ base x))
    exact ⟨0,mem_filter.mpr ⟨mem_range.mpr l,base x⟩⟩
  let t : P → Fin h := fun x => ⟨(S x).max' (ne x),mem_range.mp
    (mem_filter.mp (max'_mem _ _)).1⟩
  refine ⟨t,?_⟩
  intro x y xy
  obtain ⟨f,hf,b⟩ := (mem_filter.mp (max'_mem (S x) (ne x))).2
  obtain ⟨g,hg,bg⟩ := append_chain hf b
  have z : below y ((t x).val+1) := ⟨g,hg,fun i => (bg i).trans_lt xy⟩
  have l : (t x).val+1 < h := by
    by_contra! e
    exact no y ((show (t x).val+1 = h by omega) ▸ z)
  exact le_max' (S y) _ (mem_filter.mpr ⟨mem_range.mpr l,z⟩)

theorem height_upper (c : Height P h) : dim P ≤ F (Fintype.card P) h := by
  obtain ⟨f,hf⟩ := c.1
  have size : h ≤ Fintype.card P := by simpa using Fintype.card_le_of_injective _ hf.injective
  obtain ⟨t,ht⟩ := height_rank c.2
  let b : Fin h → ℕ := fun _ => Fintype.card P + 1
  have fit : FitsRanks t b := by
    refine ⟨ht,fun i => ?_⟩
    exact (card_le_univ _).trans (Nat.le_succ _)
  obtain ⟨u,⟨hu,_⟩,p⟩ := fill (a := b) (fun _ => Nat.succ_pos _) size ⟨t,fit⟩
  have z : Into P (K (count u)) := ranks_iff.mp ⟨u,hu,fun _ => le_rfl⟩
  exact (into_dim z).trans ((dim_K p).le.trans (height_D_le _ p (count_sum u)))

#print axioms charge
#print axioms height_upper
end OrdRanks
