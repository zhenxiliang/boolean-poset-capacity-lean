import TenBudget
import TenFloat

/-! A distribution on starting ranks and its exact marginal bounds. -/
open Finset BooleanExtensions Blocks
open scoped Classical
noncomputable section
namespace Route
set_option maxHeartbeats 1300000
variable {m h n : ℕ}

theorem vol_pos (space : span h + 2*edge m ≤ m) : 0 < volume m h := by
  have mem : edge m ∈ starts m h := mem_Icc.mpr (by omega)
  have wp : 0 < weight m h (edge m) :=
    lt_min (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  exact wp.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) mem)

theorem allowance_pos (hm : 2^30 ≤ m) (space : span h + 2*edge m ≤ m) :
    0 < allowance m h := by
  have p : (12:ℝ) < m := by exact_mod_cast (by omega : 12 < m)
  exact mul_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr p)) (Nat.cast_pos.mpr (vol_pos space))

abbrev Start (m h : ℕ) := ↥(starts m h)
def pr (j : Start m h) : ℝ := weight m h j.val / (volume m h : ℝ)
def offset (j : Start m h) (q : ℕ) := j.val + 30*(q-1)

theorem ok_range (j : Start m h) (space : span h + 2*edge m ≤ m) (q : ℕ) (qh : q ≤ h) :
    edge m ≤ offset j q ∧ offset j q + edge m ≤ m := by
  have cuts := mem_Icc.mp j.property
  unfold offset
  unfold span at cuts space
  omega

theorem pr_total (space : span h + 2*edge m ≤ m) : ∑ j : Start m h, pr j = 1 := by
  have pos := Nat.cast_pos (α:=ℝ) |>.mpr (vol_pos space)
  unfold pr
  rw [← sum_div,← Nat.cast_sum]
  have eq : ∑ j : Start m h, weight m h j.val = volume m h :=
    (sum_subtype (starts m h) (fun _ => Iff.rfl) (weight m h)).symm
  rw [eq,div_self pos.ne']

theorem single_rank (space : span h + 2*edge m ≤ m) (q : ℕ) (qh : q ≤ h) (l : ℕ) :
    ∑ j : Start m h, (if offset j q = l then pr j else 0) ≤
      (m.choose l:ℝ) / volume m h := by
  by_cases ex : ∃ j : Start m h, offset j q = l
  · obtain ⟨j,rfl⟩ := ex
    rw [sum_eq_single_of_mem j (mem_univ _),if_pos rfl]
    · have lim := (mem_Icc.mp j.property).2
      have b : weight m h j.val ≤ m.choose (offset j q) := by
        apply choose_min
        · unfold offset;omega
        · unfold span offset;omega
        · omega
      exact div_le_div_of_nonneg_right (by exact_mod_cast b) (by positivity)
    intro i _ ne
    apply if_neg
    exact fun e => ne (Subtype.ext (Nat.add_right_cancel e))
  · rw [sum_eq_zero (fun i _ => if_neg (fun e => ex ⟨i,e⟩))]
    positivity

theorem point_cost (space : span h + 2*edge m ≤ m) (q : ℕ) (qh : q ≤ h)
    (l : ℕ) (p : Prop) [Decidable p] :
    ∑ j : Start m h, pr j * (if p ∧ offset j q = l then (1:ℝ) else 0) ≤
    (if p then (1:ℝ) else 0) * ((m.choose l:ℝ) / volume m h) := by
  by_cases e : p
  · simpa [e,mul_ite] using single_rank space q qh l
  simp [e]

theorem margin (hm : 2^30 ≤ m) (space : span h + 2*edge m ≤ m)
    (left : edge m ≤ n) (right : n + edge m ≤ m)
    {L : ℝ} (cap : L ≤ allowance m h) :
    L*((m.choose n:ℝ) / volume m h) + h ≤ (1-11/(m:ℝ))*m.choose n := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn : h ≤ m := by unfold span at space;omega
  have z : m^24 ≤ m.choose n := huge_choose hm
    (by unfold edge at left;omega) (by unfold edge at right;omega)
  have u : h*m ≤ m.choose n := calc
    _ ≤ m*m := Nat.mul_le_mul_right _ hn
    _ ≤ m^24 := by rw [← pow_two];exact Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := z
  have ub : (h:ℝ) ≤ (m.choose n:ℝ)/m :=
    (le_div_iff₀ hp).mpr (by exact_mod_cast u)
  have vp : 0 < (volume m h:ℝ) := Nat.cast_pos.mpr (vol_pos space)
  apply (add_le_add (mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ (m.choose n:ℝ)/volume m h)) ub).trans
  unfold allowance
  apply le_of_eq
  field_simp
  ring

end Route
