import TenRealize
import OrdStitch
import LongCriticalPacking

/-! From the strict finite-box cut conditions to actual disjoint chains.
The number of colours is fixed before N tends to infinity. -/
open Finset Filter Real BooleanExtensions SymmetricChains LongChains.Critical
open scoped Classical Topology
noncomputable section
namespace Slots
set_option maxHeartbeats 1500000
variable {G : Type} [Fintype G] {p D : G → ℝ} {len : ℕ → G → ℕ} {q N : ℕ} {c : G → ℕ}

def loss (q : ℕ) (c : G → ℕ) (len : ℕ → G → ℕ) (N : ℕ) :=
  ∑ j : Copies c, Moment.error q N (len N j.1)

theorem vanishes (q : ℕ) (c : G → ℕ)
    (ht : ∀ g, Tendsto (fun N => (len N g:ℝ)/√(N:ℝ)) atTop (𝓝 (D g))) :
    Tendsto (loss q c len) atTop (𝓝 0) := by
  have one (g) : Tendsto (fun N => Moment.error q N (len N g)) atTop (𝓝 0) := by
    have e := (ht g).div_atTop sqrt_top
    have a := tendsto_const_nhds.div_atTop (a:=2*(q:ℝ)) (tendsto_natCast_atTop_atTop (R:=ℝ))
    have b := a.add (e.mul_const (2*Moment.price q))
    rw [zero_mul,add_zero] at b
    apply b.congr'
    exact Eventually.of_forall fun n => by
      simp only [Moment.error,div_div,Real.mul_self_sqrt (Nat.cast_nonneg n)]
      ring
  have all := tendsto_finset_sum (univ : Finset (Copies c)) (fun i _ => one i.1)
  simpa only [sum_const_zero] using all

def need (p : G → ℝ) (c : G → ℕ) (N : ℕ) (g : G) :=
   ⌈p g*(width N:ℝ)/(c g:ℝ)⌉₊

omit [Fintype G] in
theorem need_lower (hp : ∀ g, 0 < p g) (cp : ∀ g, 0 < c g) (N : ℕ) (g : G) :
    ⌊p g*(width N:ℝ)⌋₊ ≤ c g * need p c N g := by
  have h := Nat.le_ceil (p g*(width N:ℝ)/c g)
  have z := (div_le_iff₀ (Nat.cast_pos.mpr (cp g))).mp h
  have w := (Nat.floor_le (mul_nonneg (hp g).le (Nat.cast_nonneg _))).trans z
  rw [Nat.mul_comm]
  exact_mod_cast w

theorem need_upper (hp : ∀ g, 0 < p g) (hq : 0 < q) (hc : ∀ g, p g*q < c g)
    (ht : ∀ g, Tendsto (fun N => (len N g:ℝ)/√(N:ℝ)) atTop (𝓝 (D g))) :
    ∀ᶠ N in atTop, ∀ g, (need p c N g:ℝ) + loss q c len N * width N ≤ (width N:ℝ)/q := by
  rw [Filter.eventually_all]
  intro g
  have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have cp : 0 < (c g:ℝ) := lt_trans (mul_pos (hp g) qp) (hc g)
  have b := ((tendsto_const_nhds (x:=p g/(c g:ℝ))).add
    (tendsto_const_nhds.div_atTop (a:=(1:ℝ)) width_grows)).add (vanishes q c ht)
  rw [add_zero,add_zero] at b
  have u : p g / (c g:ℝ) < 1/q := by rw [div_lt_div_iff₀ cp qp,one_mul];exact hc g
  filter_upwards [b.eventually_lt_const u] with n e
  have wp := Moment.width_pos n
  have l : (p g/c g + 1/(width n:ℝ) + loss q c len n)*width n < (1/(q:ℝ))*width n :=
    mul_lt_mul_of_pos_right e wp
  rw [add_mul,add_mul,one_div_mul_cancel wp.ne',div_mul_eq_mul_div,
      one_div_mul_eq_div] at l
  have rounding := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (hp g).le wp.le) cp.le)
  unfold need
  linarith

theorem discrete : DiscreteClaim := by
  intro G fg ng dg p D len hp _ ht L b w bp _ cuts boxes
  obtain ⟨q,c,hq,hc,ok⟩ := tracks hp bp ht cuts boxes
  have cp (g) : 0 < c g :=
    Nat.cast_pos.mp (lt_trans (mul_pos (hp g) (Nat.cast_pos.mpr hq)) (hc g))
  filter_upwards [ok,need_upper hp hq hc ht,eventually_ge_atTop 32] with n tr small m
  obtain ⟨F⟩ := tr
  obtain ⟨z,d,rd⟩ := Moment.ready F m hq (fun i => need p c n i.1) (fun i => small i.1)
  exact stitch rd (need_lower hp cp n)

#print axioms discrete
end Slots
