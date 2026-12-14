import TenLarge
import TenLoss

/-! Uniform integer bounds on the maximum in Theorem C. -/
open Finset BooleanExtensions Blocks
open scoped Classical
noncomputable section
namespace LargeBlock
set_option maxHeartbeats 1100000
variable {r b h H : ℕ}

theorem params (r : ℕ) (hb : 2 ≤ b) (hp : 1 ≤ H) (cap : H ≤ 2^(r+b)) :
    ∃ a R k D : ℕ, a+R=r ∧ R ≤ Nat.clog 2 H ∧ 1 ≤ k ∧ k ≤ H ∧
      H ≤ k + Nat.clog 2 H + 1 ∧ k+D+(R+1) = 2^(b+R) := by
  let R := min r (Nat.clog 2 H)
  have rr : R ≤ r := min_le_left _ _
  have rc : R ≤ Nat.clog 2 H := min_le_right _ _
  have c : Nat.clog 2 H ≤ H := (Nat.le_pow_iff_clog_le (by decide)).mp Nat.lt_two_pow_self.le
  have gap : R+2 ≤ 2^(b+R) := by
    have e : R < 2^R := Nat.lt_two_pow_self
    have g : 2^(1+R) ≤ 2^(b+R) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add,pow_one] at g
    omega
  have enough : H ≤ 2^(b+R) := by
    rcases min_choice r (Nat.clog 2 H) with e|e
    · change R = r at e
      rwa [e,Nat.add_comm]
    · change R = Nat.clog 2 H at e
      apply (Nat.le_pow_iff_clog_le (by decide)).mpr
      omega
  let k := min H (2^(b+R) - (R+1))
  exact ⟨r-R,R,k,2^(b+R)-(R+1)-k,by omega,rc,by unfold k;omega,min_le_left _ _,
    by unfold k;omega,by unfold k;omega⟩

theorem witness (full : Bool) (r : ℕ) (hb : 2 ≤ b) (hh : 1 ≤ h) :
    ∃ d ∈ Losses full r b h,
      effective r b h ≤ d + b + 2*Nat.clog 2 (effective r b h) + 1 := by
  have hp : 1 ≤ effective r b h := le_min hh (Nat.one_le_pow _ _ (by decide))
  obtain ⟨a,R,k,D,e,rc,kp,kh,hk,count⟩ := params r hb hp (min_le_right _ _)
  subst r
  have hd := decomp (a:=a) (R:=R) (D:=D) kp (kh.trans (min_le_left _ _))
  obtain ⟨opt,eq⟩ := exact_opt (a:=a) kp count
  letI : Nonempty (V a R k D) := ⟨centre⟩
  refine ⟨_,full_loss hd opt eq full,?_⟩
  have ge := real_obstruction (a:=a) (R:=R) (D:=D) kp
  omega

theorem two_sided (full : Bool) (r : ℕ) (hb : 2 ≤ b) (hh : 1 ≤ h) :
    worst full r b h ∈ Losses full r b h ∧
    effective r b h ≤ worst full r b h + b + 2*Nat.clog 2 (effective r b h) + 1 ∧
    worst full r b h ≤ effective r b h + 2*Nat.clog 2 (effective r b h) + 2 := by
  obtain ⟨d,mem,bound⟩ := witness full r hb hh
  have mx : worst full r b h ∈ Losses full r b h :=
    Nat.sSup_mem ⟨d,mem⟩ (losses_bdd _ _ _ hh)
  have le := le_worst hh mem
  exact ⟨mx,by omega,loss_bound hh mx⟩

theorem clog_sq (hp : 1 ≤ H) : (Nat.clog 2 H)^2 ≤ 16*H := by
  have sq (n : ℕ) (l : 4 ≤ n) : n^2 ≤ 2^n := by
    induction n, l using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ (2:ℕ)]
      nlinarith
  by_cases e : 4 ≤ Nat.clog 2 H
  · have step : 2^(Nat.clog 2 H - 1) < H := by
      by_contra! a
      have u := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp a
      omega
    have p := sq _ e
    have z : 2^(Nat.clog 2 H) = 2^(Nat.clog 2 H-1)*2 :=
      (congrArg (fun n : ℕ => 2^n) (show Nat.clog 2 H = Nat.clog 2 H-1+1 by omega)).trans
        (pow_succ _ _)
    omega
  · nlinarith

/-- Finite epsilon formulation. For every integer q ≥ 1 we bound the
relative error by 1/q once H ≥ 1024 q² and H ≥ 4qb. -/
theorem leading_one (full : Bool) (r : ℕ) (hb : 2 ≤ b) (hh : 1 ≤ h)
    {q : ℕ} (hq : 1 ≤ q) (scale : 1024*q^2 ≤ effective r b h)
    (small : 4*q*b ≤ effective r b h) :
    q * worst full r b h ≤ q * effective r b h + effective r b h ∧
    q * effective r b h ≤ q * worst full r b h + effective r b h := by
  let H := effective r b h
  have hp : 1 ≤ H := le_min hh (Nat.one_le_pow _ _ (by decide))
  let z := Nat.clog 2 H
  obtain ⟨_,lb,ub⟩ := two_sided full r hb hh
  change H ≤ worst full r b h + b + 2*z + 1 at lb
  change worst full r b h ≤ H + 2*z + 2 at ub
  change 1024*q^2 ≤ H at scale
  change 4*q*b ≤ H at small
  have sq : z^2 ≤ 16*H := clog_sq hp
  have prod : (8*q*z)^2 ≤ H^2 := by
    calc
      _ = 64*q^2*z^2 := by ring
      _ ≤ 64*q^2*(16*H) := Nat.mul_le_mul_left _ sq
      _ = 1024*q^2*H := by ring
      _ ≤ _ := by simpa only [sq, pow_two] using Nat.mul_le_mul_right H scale
  have zz : 8*q*z ≤ H := by nlinarith
  have qb : 8*q ≤ H := by nlinarith
  constructor
  · change _ ≤ q*H+H
    nlinarith [Nat.mul_le_mul_left q ub]
  · change q*H ≤ _ + H
    nlinarith [Nat.mul_le_mul_left q lb]

end LargeBlock

