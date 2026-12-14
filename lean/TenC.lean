import TenCor
open Finset BooleanExtensions Blocks Real
open scoped Classical
noncomputable section
namespace Route
set_option maxHeartbeats 1450000
variable {h H r b d : ℕ} {full : Bool}

theorem large_integer (full : Bool) (r : ℕ) (hb : 16 ≤ b) (hh : 1 ≤ h)
    (big : 8*b < effective r b h) :
    effective r b h ≤ 8 * worst full r b h := by
  let H := effective r b h
  have p : 128 < H := by unfold H;omega
  let l := Nat.clog 2 H
  have cl : l^2 ≤ 16*H := LargeBlock.clog_sq (by omega)
  have q : 8*l + 4 ≤ 3*H := by
    by_contra! e
    have z : (3*H)^2 ≤ (8*l+4)^2 := Nat.pow_le_pow_left e.le 2
    have a : 3*H - 4 ≤ 8*l := by omega
    have eq : (3*H-4)^2 ≤ (8*l)^2 := Nat.pow_le_pow_left a 2
    have hs : (3*H-4+4:ℕ)^2 = (3*H)^2 := by rw [Nat.sub_add_cancel (by omega)]
    nlinarith
  have lbd := (LargeBlock.two_sided full r (by omega : 2 ≤ b) hh).2.1
  change H ≤ _ + b + 2*l + 1 at lbd
  change H ≤ _
  change 8*b < H at big
  omega

theorem scale_C_low (full : Bool) (hr : 2 ≤ r) (hb : 16 ≤ b) (hh : 4 ≤ h) :
    scaleC b (effective r b h) ≤ (1048577:ℝ) * worst full r b h := by
  let H := effective r b h
  have le : H ≤ h := min_le_left _ _
  have hp : 4 ≤ H := le_min hh
    ((show 4 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have bp : (0:ℝ) < b := Nat.cast_pos.mpr (by omega)
  change 1 + min (H:ℝ) ((H:ℝ)^2/b) ≤ _
  by_cases small : H ≤ 8*b
  · obtain ⟨u,v⟩ := LongChains.worst_lower full hr hb hp small le
    have one : (1:ℝ) ≤ worst full r b h := by exact_mod_cast u
    have z : (H:ℝ)^2 / b ≤ (1048576:ℝ) * worst full r b h := by
      rw [div_le_iff₀ bp,mul_right_comm]
      exact_mod_cast v
    linarith [min_le_right (H:ℝ) ((H:ℝ)^2/b)]
  · have e : H ≤ 8*worst full r b h := large_integer full r hb (by omega) (lt_of_not_ge small)
    have a : (H:ℝ) ≤ 8*worst full r b h := by exact_mod_cast e
    have c : (4:ℝ) ≤ H := by exact_mod_cast hp
    linarith [min_le_left (H:ℝ) ((H:ℝ)^2/b)]

theorem theorem_C (full : Bool) (hr : 2 ≤ r) (hb : 16 ≤ b) (hh : 4 ≤ h) :
    worst full r b h ∈ Losses full r b h ∧
    scaleC b (effective r b h) ≤ (1048577:ℝ) * worst full r b h ∧
    (worst full r b h:ℝ) ≤ 2^48 * scaleC b (effective r b h) := by
  have mx := (LargeBlock.two_sided full r (by omega : 2 ≤ b) (by omega : 1 ≤ h)).1
  exact ⟨mx,scale_C_low full hr hb hh,scale_C_up hb (by omega) mx⟩

theorem small_psi (small : (2^47*h)^2 ≤ b) :
    (2:ℝ)^45 * Psi (b+1) h < 1 := by
  have a : ((2:ℝ)^47*h)^2 ≤ b := by exact_mod_cast small
  let z := (h:ℝ)/√(b+1:ℝ)
  have s : (2:ℝ)^47*z ≤ 1 := by
    unfold z
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact le_sqrt_of_sq_le (by linarith)
  have sq : z^2 = (h:ℝ)^2 / (b+1:ℝ) := by unfold z;rw [div_pow,sq_sqrt (by positivity)]
  have p : 0 ≤ z := by unfold z;positivity
  have t : z^2 ≤ z := by nlinarith
  unfold Psi
  push_cast
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  rw [← sq]
  change (2:ℝ)^45 * (z + z^2) < 1
  linarith

/-- One extra bit is sufficient even when the prefix length is zero. -/
theorem one_more (hh : 1 ≤ h) (small : (2^47*h)^2 ≤ b) (mem : d ∈ Losses full r b h) :
    d ≤ 1 := by
  obtain ⟨P,I,po,fp,fi,ne,A,i,hd,hs,cap,_,_,eq⟩ := mem
  have op := opt_star i
  rw [hs] at op
  obtain ⟨g,w,L,hf,bd⟩ := opt_load i op cap
  have p : 0 < L := load_pos i hf
  have e : logb 2 L ≤ b := (logb_le_iff_le_rpow (by norm_num) p).mpr (by rwa [rpow_natCast])
  have a := small_psi small
  have z := dim_le (theorem_A hd hh op.1 hf (m:=b+1) (by omega)
    (by rw [Nat.cast_add,Nat.cast_one];linarith))
  omega

theorem exact_one (full : Bool) (hr : 2 ≤ r) (hb : 16 ≤ b) (hh : 4 ≤ h)
    (small : (2^47*h)^2 ≤ b) : worst full r b h = 1 := by
  have up := one_more (by omega) small (theorem_C full hr hb hh).1
  have lh : h ≤ 8*b := by nlinarith
  exact le_antisymm up (LongChains.worst_lower full hr hb hh lh le_rfl).1

#print axioms corollary_A1
#print axioms theorem_C
#print axioms exact_one
#print axioms LargeBlock.leading_one
end Route
