import TenRate
open Real Filter
open scoped Topology
noncomputable section
namespace Boxes
set_option maxHeartbeats 1400000
variable {a α β : ℝ} {b : ℕ → ℕ} {u l : ℕ}

theorem choose_beta (p : 0 < α) (q : α < 1/2) :
    ∃! β, (0 < β ∧ β < 1/4) ∧ entropy (2*β) = 2*α := by
  have pos := log_two
  have mem : 2*α*log 2 ∈ Set.Icc (binEntropy 0) (binEntropy 2⁻¹) := by
    rw [binEntropy_zero,binEntropy_two_inv]
    exact ⟨by positivity,by nlinarith⟩
  obtain ⟨x,⟨l,h⟩,eq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2⁻¹)
    binEntropy_continuous.continuousOn mem
  have lx : 0 < x := lt_of_le_of_ne l (by rintro rfl;rw [binEntropy_zero] at eq;nlinarith)
  have hx : x < 2⁻¹ := lt_of_le_of_ne h (by
    intro e;rw [e,binEntropy_two_inv] at eq;nlinarith)
  refine ⟨x/2,⟨⟨by linarith,by linarith⟩,?_⟩,?_⟩
  · rw [entropy,show 2*(x/2)=x by ring,eq,mul_div_cancel_right₀ _ pos.ne']
  · rintro y ⟨⟨py,qy⟩,ey⟩
    rw [entropy,div_eq_iff pos.ne'] at ey
    have c : 2*y=x := binEntropy_strictMonoOn.injOn (by constructor <;> linarith)
      ⟨l,h⟩ (ey.trans eq.symm)
    linarith

theorem even_top : Tendsto (fun l : ℕ => 2*l) atTop atTop :=
  tendsto_atTop_mono (fun l => show id l ≤ 2*l by dsimp;omega) tendsto_id

theorem vanishing (c : ℕ) : Tendsto (fun l => rate (2*l) c) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp even_top)

theorem double_limit
    (lim : Tendsto (fun l => rate (2*l) (b l)) atTop (𝓝 α)) :
    Tendsto (fun l => rate l (b l)) atTop (𝓝 (2*α)) := by
  apply (lim.const_mul 2).congr'
  filter_upwards [eventually_gt_atTop 0] with l hl
  simp only [rate,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem mass_dominates (pb : ∀ l, 1 ≤ b l)
    (lim : Tendsto (fun l => rate (2*l) (b l)) atTop (𝓝 α))
    (p : 0 < a) (q : a < 1/4) (gap : 2*α < binEntropy (2*a)) :
    ∀ᶠ l in atTop, 4*b l ≤ l.choose (cut a l) := by
  have g := ((double_limit (vanishing 4)).add (double_limit lim))
  rw [mul_zero,zero_add] at g
  have d := (rates (n:=id) tendsto_id (by linarith : 0 < 2*a)
    (by linarith) (cut_ratio p)).1
  filter_upwards [g.eventually_lt d gap] with l h
  exact (rate_large (Nat.mul_pos (by decide) (pb _))
    (by rw [rate_add (by decide) (pb l)];exact h : rate l (4*b l) < rate l (l.choose (cut a l)))).le

theorem low_comp (pb : ∀ l, 1 ≤ b l)
    (lim : Tendsto (fun l => rate (2*l) (b l)) atTop (𝓝 α))
    (p : 0 < a) (q : a < 1/4) (gap : 2*α < binEntropy (2*a)) :
    ∀ᶠ l in atTop, 0 < maxCopies (2*l) (b l) ∧
      rate (2*l) ((2*l).choose (l-cut a l)) - rate (2*l) 8 - rate (2*l) (b l) ≤
        rate (2*l) (maxCopies (2*l) (b l)) := by
  filter_upwards [mass_dominates pb lim p q gap,cut_good p q] with i h e
  let K := (2*i).choose (i-cut a i)
  let J := maxCopies (2*i) (b i)
  have d : 4*b i ≤ K := h.trans ((Nat.choose_symm e.2.le).ge.trans
    (Nat.choose_le_choose _ (by omega)))
  have pos := pb i
  have z : K / (4*b i) ≤ J := lower_copies pos e.1 e.2.le (by omega)
  have g := Nat.lt_mul_div_succ K (show 0 < 4*b i by omega)
  have pJ : 0 < J := by
    have w : 1 ≤ K / (4*b i) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have cap : K ≤ 8*b i*J := by
    nlinarith [Nat.mul_le_mul_left (4*b i) (show K / (4*b i)+1 ≤ 2*J by omega)]
  have z' := rate_mono (2*i) (show 0 < K by omega) cap
  rw [rate_add (by positivity) pJ,rate_add (by decide) pos] at z'
  exact ⟨pJ,by change rate (2*i) K - _ - _ ≤ rate (2*i) J;linarith⟩

theorem high_comp (pb : ∀ l, 1 ≤ b l)
    (lim : Tendsto (fun l => rate (2*l) (b l)) atTop (𝓝 α))
    (p : 0 < a) (q : a < 1/4) (gap : binEntropy (2*a) < 2*α)
    (jpos : ∀ᶠ l in atTop, 0 < maxCopies (2*l) (b l)) :
    ∀ᶠ l in atTop, rate (2*l) (maxCopies (2*l) (b l)) ≤ rate (2*l) 4 +
      rate (2*l) (tail (2*l) (l-cut a l+1)) - rate (2*l) (b l) := by
  have d := (rates (n:=id) tendsto_id (by linarith : 0 < 2*a)
    (by linarith) (cut_ratio p)).2
  have g := (double_limit (vanishing 2)).add d
  rw [mul_zero,zero_add] at g
  filter_upwards [g.eventually_lt (double_limit lim) gap,jpos] with i small jp
  have tpos (m j : ℕ) : 0 < tail m (j+1) := by
    have y := Finset.single_le_sum (s:=Finset.range (j+1)) (f:=m.choose)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ j))
    exact lt_of_lt_of_le (by simp) y
  have z : 2*tail i (cut a i+1) < b i := rate_large
    (Nat.mul_pos (by decide) (tpos _ _)) (by rw [rate_add (by decide) (tpos _ _)];exact small)
  have up := upper_copies (pb i) i (cut a i)
  have v : tail (2*i) (i-cut a i) ≤ tail (2*i) (i-cut a i+1) := by
    unfold tail
    rw [Finset.sum_range_succ]
    omega
  have e : maxCopies (2*i) (b i) * b i ≤ 4 * tail (2*i) (i-cut a i+1) := by
    nlinarith [Nat.mul_le_mul_left (maxCopies (2*i) (b i))
      (show b i ≤ 2*(b i - tail i (cut a i+1)) by omega)]
  have s := rate_mono (2*i) (Nat.mul_pos jp (pb i)) e
  rw [rate_add jp (pb i),rate_add (by decide) (tpos _ _)] at s
  linarith
end Boxes
