import LongLocal

/-! Uniform control of single layers in a central window. -/
namespace LongChains.Critical
open Real Finset SymmetricChains Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 900000
variable {N i a : ℕ} {B : ℝ}

def layer (N i : ℕ) := N.choose ((N-i)/2)
def error (B : ℝ) (N : ℕ) := B*(1+B^2)/√(N:ℝ)

theorem log_error {n x d l : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (hd : x ≤ d)
    (di : d ≤ x+1) (db : d ≤ B*√n) (dh : 2*d ≤ n) (big : 1 ≤ B*√n)
    (hl : 0 ≤ l) (low : d^2-1 ≤ 2*(n+d)*l) (high : 2*(n-d+2)*l ≤ d^2) :
    |l - x^2/(2*n)| ≤ B*(1+B^2)/√n := by
  have b : l ≤ B^2 := by
    apply le_of_mul_le_mul_left _ hn
    have q := pow_le_pow_left₀ (hx.trans hd) db 2
    rw [mul_pow,sq_sqrt hn.le] at q
    nlinarith only [q,high,hl,mul_le_mul_of_nonneg_right dh hl]
  have h : d*l ≤ B*√n*B^2 := mul_le_mul db b hl (by linarith)
  have p : d^2 ≤ x^2 + 2*B*√n := by nlinarith
  have q : x^2 ≤ d^2 := pow_le_pow_left₀ hx hd _
  have e : l - x^2/(2*n) = (2*n*l - x^2)/(2*n) := by field_simp; ring
  have r : B*(1+B^2)/√n = (2*B*√n*(1+B^2))/(2*n) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    nlinarith only [congrArg (fun t => 2*B*(1+B^2)*t) (sq_sqrt hn.le)]
  rw [e,abs_div,abs_of_pos (show 0 < 2*n by positivity),r,
    div_le_div_iff_of_pos_right (by positivity),abs_le]
  constructor <;> nlinarith only [p,q,h,high,low,big,hl]

theorem local_bound (hn : 0 < N) (hi : i ≤ N) (hb : 1 ≤ B)
    (near : (i:ℝ)+1 ≤ B*√(N:ℝ)) (room : 2*B ≤ √(N:ℝ)) :
    |(layer N i:ℝ) / width N - A (i/√(N:ℝ))| ≤ error B N := by
  let a := (N-i)/2
  have p : 0 < (N:ℝ) := by exact_mod_cast hn
  have ha : a ≤ N/2 := by unfold a; omega
  let d := (N:ℝ)-2*a
  let l := log (width N) - log (N.choose a)
  have lower : (i:ℝ) ≤ d := by
    unfold d
    rw [le_sub_iff_add_le]
    exact_mod_cast (show i+2*a ≤ N by unfold a; omega)
  have upper : d ≤ (i:ℝ)+1 := by
    unfold d
    rw [sub_le_iff_le_add]
    exact_mod_cast (show N ≤ i+1+2*a by unfold a; omega)
  have bd := upper.trans near
  have dh : 2*d ≤ N := by
    have e := mul_le_mul_of_nonneg_right room (sqrt_nonneg (N:ℝ))
    nlinarith only [bd,e,sq_sqrt p.le]
  obtain ⟨u,v⟩ := log_bounds ha
  have x : (0:ℝ) < N.choose a := by exact_mod_cast Nat.choose_pos (show a ≤ N by omega)
  have y : (0:ℝ) < width N := by exact_mod_cast Nat.choose_pos (show N/2 ≤ N by omega)
  have pl : 0 ≤ l := sub_nonneg.mpr (log_le_log x (Nat.cast_le.mpr (Nat.choose_le_middle _ _)))
  have lo : d^2-1 ≤ 2*((N:ℝ)+d)*l := by unfold d l; linarith only [u]
  have up : 2*((N:ℝ)-d+2)*l ≤ d^2 := by unfold d l; linarith only [v]
  have w := log_error p (Nat.cast_nonneg i) lower upper bd dh
    (by linarith only [near,Nat.cast_nonneg (α:=ℝ) i]) pl lo up
  have e : (layer N i:ℝ) / width N = exp (-l) := by
    unfold l
    rw [neg_sub,exp_sub,exp_log x,exp_log y]
    rfl
  have t : 0 ≤ error B N := by unfold error; positivity
  rw [e,A,div_pow,sq_sqrt p.le,div_div,mul_comm (N:ℝ) 2,abs_le]
  obtain ⟨l1,l2⟩ := abs_le.mp w
  constructor
  · rw [neg_le_sub_iff_le_add]
    linarith only [exp_error (x:=(i:ℝ)^2/(2*N)) (by positivity) t l2]
  · exact exp_error pl t (by unfold error; linarith only [l1])

theorem sqrt_top : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop ⌈b^2⌉₊] with N hn
  exact le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))

theorem error_tends (B : ℝ) : Tendsto (error B) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (sqrt_top)

theorem uniform_local (hb : 0 ≤ B) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, (i:ℝ) ≤ B*√(N:ℝ) →
      |(layer N i : ℝ) / width N - A (i/√(N:ℝ))| ≤ error (B+1) N := by
  have t : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop :=
    sqrt_top
  filter_upwards [t.eventually (eventually_ge_atTop (2*(B+1))),eventually_ge_atTop 1]
    with N big pos
  intro i hi
  have room : (i:ℝ) ≤ N := by nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]
  exact local_bound pos (by exact_mod_cast room) (by linarith) (by linarith) big

#print axioms uniform_local
end
end LongChains.Critical
