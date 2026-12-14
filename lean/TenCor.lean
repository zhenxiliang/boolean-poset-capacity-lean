import TenMain
import TenSharp
import LongWorst
open Finset BooleanExtensions Blocks Real
open scoped Classical
noncomputable section
namespace Route
set_option maxHeartbeats 1400000
variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I]
    {A : Set P} {idx : A → I} {h r b m : ℕ} {x : ℝ}

def correction (x : ℝ) (h : ℕ) := (h:ℝ)/√(1+x) + min (h:ℝ) ((h:ℝ)^2/(1+x))

theorem correct_pos (p : 0 ≤ x) (hh : 1 ≤ h) : 0 < correction x h := by
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  unfold correction
  positivity

theorem correct_scale (p : 0 ≤ x) (hh : 1 ≤ h)
    (hi : x + 2^47 * correction x h ≤ (m:ℝ)) :
    Psi m h ≤ 2 * correction x h := by
  have u := correct_pos p hh
  have pos : (1:ℝ) ≤ m := by
    have a : 0 < (m:ℝ) := by linarith
    exact_mod_cast (show 1 ≤ m from Nat.cast_pos.mp a)
  have y : 1+x ≤ 2*(m:ℝ) := by linarith
  have mp : (0:ℝ) < m := by linarith
  have h1 : (h:ℝ)/√(m:ℝ) ≤ 2*((h:ℝ)/√(1+x)) := by
    have cmp : √(1+x) ≤ 2*√(m:ℝ) := by
      rw [sqrt_le_iff]
      exact ⟨by positivity,by rw [mul_pow,sq_sqrt mp.le];linarith⟩
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg (α:=ℝ) h)]
  unfold Psi
  apply (min_le_right _ _).trans
  rw [correction,mul_add]
  apply add_le_add h1
  rcases le_total (h:ℝ) ((h:ℝ)^2/(1+x)) with l|l
  · rw [min_eq_left l]
    have hh' : (h:ℝ) ≤ correction x h := by
      rw [correction,min_eq_left l];exact le_add_of_nonneg_left (by positivity)
    have le : (h:ℝ) ≤ m := by linarith
    rw [div_le_iff₀ mp]
    nlinarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) h)]
  · rw [min_eq_right l,← mul_div_assoc,div_le_div_iff₀ mp (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left y (sq_nonneg (h:ℝ))]

theorem corollary [Nonempty P] (hd : Decomposition idx h) (hh : 1 ≤ h) (op : OptAt idx r) :
    ⌈logb 2 (Lambda idx)⌉₊ ≤ dim P ∧
    dim P ≤ ⌈logb 2 (Lambda idx) + 2^47 * correction (logb 2 (Lambda idx) - r) h⌉₊ := by
  refine ⟨log_ceiling _,?_⟩
  obtain ⟨len,g,w,L,hf,eq⟩ := op
  have floor := unit_floor hf len
  let x := logb 2 L
  have p : 0 ≤ x := logb_nonneg (by norm_num) floor
  have u := correct_pos p hh
  let m := ⌈x + 2^47 * correction x h⌉₊
  have mp : 1 ≤ m := Nat.ceil_pos.mpr (by positivity)
  have hi : x + 2^47 * correction x h ≤ (m:ℝ) := Nat.le_ceil _
  have cmp := correct_scale p hh hi
  have fit : Admits P (r+m) := theorem_A hd hh len hf mp (by change _ < (m:ℝ)-x;linarith)
  rw [eq,capacity_log _ floor,add_sub_cancel_left,add_assoc,add_comm (r:ℝ),
    Nat.ceil_add_natCast (by change 0 ≤ x+_;positivity),Nat.add_comm]
  exact dim_le fit

theorem corollary_A1 [Nonempty P] (hd : Decomposition idx h) (hh : 2 ≤ h) :
    ⌈logb 2 (Lambda idx)⌉₊ ≤ dim P ∧
    dim P ≤ ⌈logb 2 (Lambda idx) + 2^47 * correction (logb 2 (Lambda idx) - rStar idx) h⌉₊ :=
  corollary hd (by omega) (opt_star idx)

def scaleC (b H : ℕ) := (1:ℝ) + min (H:ℝ) ((H:ℝ)^2/b)

theorem scale_C_up {d : ℕ} {full : Bool} (hb : 16 ≤ b) (hh : 1 ≤ h)
    (mem : d ∈ Losses full r b h) :
    (d:ℝ) ≤ 2^48 * scaleC b (effective r b h) := by
  obtain ⟨P,I,po,fp,fi,ne,A,i,hd,hs,cap,lo,_,eq⟩ := mem
  let H := effective r b h
  have hp : 1 ≤ H := le_min hh (Nat.one_le_pow _ _ (by decide))
  have op := opt_star i
  rw [hs] at op
  have lb := star_le_log op
  let x := logb 2 (Lambda i) - r
  have pos : 0 ≤ x := sub_nonneg.mpr lb
  have hceil := (dyadic_iff i (r+b)).mpr ⟨cap,lo⟩
  have q : 0 ≤ logb 2 (Lambda i) := (Nat.cast_nonneg r).trans lb
  have rr := Nat.ceil_lt_add_one q
  have le := Nat.le_ceil (logb 2 (Lambda i))
  rw [hceil,Nat.cast_add] at rr le
  have bound := (corollary (truncate_size hd cap) hp op).2
  have cp := correct_pos pos hp
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ logb 2 (Lambda i)+2^47*correction x H by positivity)
  have fact : (dim P:ℝ) < logb 2 (Lambda i)+2^47*correction x H+1 :=
    lt_of_le_of_lt (Nat.cast_le.mpr bound) ceil
  have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr (by omega)
  have A1 : (b:ℝ) ≤ 1+x := by unfold x;linarith
  have up : ((H:ℝ)^2/(1+x)) ≤ (H:ℝ)^2/b := div_le_div_of_nonneg_left (by positivity) bp A1
  have c : correction x H ≤ 1 + 2*min (H:ℝ) ((H:ℝ)^2/b) := by
    have e : (H:ℝ)/√(1+x) ≤ 1 + min (H:ℝ) ((H:ℝ)^2/b) := by
      rw [add_min]
      apply le_min
      · have a : (1:ℝ) ≤ √(1+x) := le_sqrt_of_sq_le (by linarith)
        exact (div_le_self (by positivity) a).trans (le_add_of_nonneg_left (by norm_num))
      · have z : ((H:ℝ)/√(1+x))^2 = (H:ℝ)^2/(1+x) := by rw [div_pow,sq_sqrt (by linarith)]
        nlinarith [sq_nonneg ((H:ℝ)/√(1+x) - 1)]
    unfold correction
    linarith [min_le_min (le_refl (H:ℝ)) up]
  rw [eq,Nat.cast_sub ((log_ceiling i).trans' hceil.ge),Nat.cast_add]
  change _ ≤ 2^48*scaleC b H
  unfold scaleC
  linarith
end Route
