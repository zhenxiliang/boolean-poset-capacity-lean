import TenExponent
open Real Filter Set
open scoped Topology
noncomputable section
namespace Boxes
set_option maxHeartbeats 1400000
variable {α β : ℝ} {b : ℕ → ℕ}

theorem natural_limit (pb : ∀ l, 1 ≤ b l)
    (lim : Tendsto (fun l => rate (2*l) (b l)) atTop (𝓝 α))
    (lp : 0 < β) (up : β < 1/4) (root : binEntropy (2*β) = 2*α) :
    Tendsto (fun l => rate (2*l) (maxCopies (2*l) (b l))) atTop
      (𝓝 (binEntropy (1/2-β) - α)) := by
  have cont : Continuous (fun x => binEntropy (1/2-x) - α) :=
    (binEntropy_continuous.comp (continuous_const.sub continuous_id)).sub continuous_const
  have lo (a) (ag : β < a) (ah : a < 1/4) :=
    low_comp pb lim (lp.trans ag) ah (by
      rw [← root]
      apply binEntropy_strictMonoOn
      · constructor <;> linarith
      · constructor <;> linarith
      · linarith)
  have jp : ∀ᶠ i in atTop, 0 < maxCopies (2*i) (b i) := by
    obtain ⟨a,g,h⟩ := exists_between up
    exact (lo a g h).mono fun _ u => u.1
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have U : ∀ᶠ a in 𝓝[>] β, x < binEntropy (1/2-a)-α :=
      ((cont.tendsto β).eventually_const_lt hx).filter_mono nhdsWithin_le_nhds
    have V : ∀ᶠ a in 𝓝[>] β, a < 1/4 :=
      (gt_mem_nhds up : ∀ᶠ a in 𝓝 β, a < 1/4).filter_mono nhdsWithin_le_nhds
    obtain ⟨a,hx',ah,ga⟩ := (U.and (V.and (self_mem_nhdsWithin :
      ∀ᶠ a in 𝓝[>] β, a ∈ Ioi β))).exists
    have ag : β < a := ga
    have p := (rates even_top (by linarith : 0 < 1/2-a) (by linarith)
      (cut_other (lp.trans ag) ah)).1
    have t := (p.sub (vanishing 8)).sub lim
    rw [sub_zero] at t
    filter_upwards [t.eventually_const_lt hx',lo a ag ah] with i j k
    exact j.trans_le k.2
  · intro x hx
    have U : ∀ᶠ a in 𝓝[<] β, binEntropy (1/2-a)-α < x :=
      ((cont.tendsto β).eventually_lt_const hx).filter_mono nhdsWithin_le_nhds
    have V : ∀ᶠ a in 𝓝[<] β, 0 < a :=
      (lt_mem_nhds lp : ∀ᶠ a in 𝓝 β, 0 < a).filter_mono nhdsWithin_le_nhds
    obtain ⟨a,hx',ah,ga⟩ := (U.and (V.and (self_mem_nhdsWithin :
      ∀ᶠ a in 𝓝[<] β, a ∈ Iio β))).exists
    have ag : a < β := ga
    have p := (rates even_top (by linarith : 0 < 1/2-a) (by linarith)
      (cut_other ah (ag.trans up))).2
    have t := ((vanishing 4).add p).sub lim
    rw [zero_add] at t
    have g : binEntropy (2*a) < 2*α := by
      rw [← root]
      apply binEntropy_strictMonoOn
      · constructor <;> linarith
      · constructor <;> linarith
      · linarith
    filter_upwards [t.eventually_lt_const hx',high_comp pb lim ah (ag.trans up) g jp] with i j k
    exact k.trans_lt j

theorem copy_limit (pb : ∀ l, 1 ≤ b l)
    (lim : Tendsto (fun l => rate2 (2*l) (b l)) atTop (𝓝 α))
    (lp : 0 < β) (up : β < 1/4) (root : entropy (2*β) = 2*α) :
    Tendsto (fun l => rate2 (2*l) (maxCopies (2*l) (b l))) atTop
      (𝓝 (entropy (1/2-β) - α)) ∧ entropy (1/2-β) - α < 1-α := by
  have t : Tendsto (fun l => rate (2*l) (b l)) atTop (𝓝 (α * log 2)) := by
    simpa only [rate_conv] using lim.mul_const (log 2)
  rw [entropy,div_eq_iff log_two.ne',mul_assoc] at root
  have a := (natural_limit pb t lp up root).div_const (log 2)
  rw [sub_div,mul_div_cancel_right₀ _ log_two.ne'] at a
  have z : entropy (1/2-β) < 1 :=
    (div_lt_one log_two).mpr (binEntropy_lt_log_two.mpr (by linarith))
  refine ⟨?_,by linarith⟩
  apply a.congr'
  exact Eventually.of_forall fun i => by dsimp only;rw [rate_conv,mul_div_cancel_right₀ _ log_two.ne']

#print axioms copy_limit
end Boxes
