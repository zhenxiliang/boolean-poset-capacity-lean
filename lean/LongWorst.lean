import LongExamples

/-!
# Integer loss under exact dyadic saturation, including the quadratic regime
GPT、甄喜亮、胡涵

The same witness works for either class of inputs. Constants are uniform
over all prefix lengths at least two and all suffix lengths at least 16.
-/
namespace LongChains
open Real Blocks BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {r b s k h H N : ℕ}

def extra (b k : ℕ) := if k^2 < 64*b then 0 else k^2/(32*b)

theorem extra_le (hb : 0 < b) (hk : k ≤ b) : extra b k < b := by
  unfold extra
  split
  · exact hb
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  nlinarith [Nat.pow_le_pow_left hk 2]

theorem extra_cost (hb : 0 < b) (k : ℕ) : k^2 ≤ 64*b*(extra b k+1) := by
  unfold extra
  split
  · omega
  · have q := Nat.lt_mul_div_succ (k^2) (show 0 < 32*b by omega)
    nlinarith

theorem extra_spec (hb : 0 < b) (hs : 0 < extra b k) :
    2 ≤ extra b k ∧ 32*b*extra b k ≤ k^2 := by
  unfold extra at *
  split at hs
  · omega
  · rename_i big
    rw [if_neg big]
    exact ⟨(Nat.le_div_iff_mul_le (by omega)).mpr (by omega),Nat.mul_div_le _ _⟩

theorem exp_room (hs : 2 ≤ s) (hN : N ≤ 2*b) (hk : 2 ≤ k)
    (cost : 32*b*s ≤ k^2) : 2*N*(s+2) ≤ (k-1)^2 := by
  have sq := Nat.pow_le_pow_left (show k ≤ 2*(k-1) by omega) 2
  calc
    _ ≤ 2*(2*b)*(2*s) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := by nlinarith

theorem exp_two_pow (n : ℕ) (hn : 0 < n) : (2:ℝ)^n < exp n := by
  have t : (2:ℝ) < exp 1 := by simpa [one_add_one_eq_two] using add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)
  simpa only [← exp_nat_mul,mul_one] using
    pow_lt_pow_left₀ t (by norm_num) (Nat.ne_of_gt hn)

theorem tails_small (hN : N = b+s+1) (fit : k-1 ≤ N+1)
    (room : 2*N*(s+2) ≤ (k-1)^2) : tails N (k-1) < 2^b := by
  have pn : 0 < N := by omega
  let q := ((k-1:ℕ):ℝ)^2/(2*N)
  have large : ((s+2:ℕ):ℝ) ≤ q := by
    unfold q
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast room
  have e : (2:ℝ)^(s+2) < exp q :=
    (exp_two_pow _ (by omega)).trans_le (exp_le_exp.mpr large)
  suffices (tails N (k-1) : ℝ) < (2:ℝ)^b by exact_mod_cast this
  apply lt_of_le_of_lt (tail_bound pn fit)
  change 2^N * (2 * exp (-q)) < (2:ℝ)^b
  rw [exp_neg,←mul_assoc,←div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  have eq : N+1 = b+(s+2) := by omega
  rw [←pow_succ,eq,pow_add]
  exact mul_lt_mul_of_pos_left e (by positivity)

theorem sat_enough (hk : 0 < k) (room : k+1 ≤ b) :
    2^b ≤ k*satRows b k := by
  have p := Nat.lt_two_pow_self (n:=b)
  have h := Nat.mod_add_div (2^(b+1)-2) k
  have e := Nat.mod_lt (2^(b+1)-2) hk
  rw [pow_succ] at h e
  unfold satRows
  rw [pow_succ]
  omega

/-- The poset of §5.2 fails even with the indicated additional bits. -/
theorem full_obstruction (hr : 2 ≤ r) (hk : 2 ≤ k) (room : k+1 ≤ b) :
    r+b+extra b k < dim (Full r b k) := by
  by_cases hs : extra b k = 0
  · rw [hs,add_zero]
    exact full_base hr hk room
  have hb : 0 < b := by omega
  obtain ⟨lo,cost⟩ := extra_spec hb (Nat.pos_of_ne_zero hs)
  have hi := extra_le hb (show k ≤ b by omega)
  let N := b+extra b k+1
  have nn : N ≤ 2*b := by unfold N; omega
  have fit : k-1 ≤ N+1 := by unfold N; omega
  have few : tails N (k-1) < 2^b := tails_small rfl fit (exp_room lo nn hk cost)
  exact full_rank_bound hr (by omega) rfl fit (few.trans_le (sat_enough (by omega) room))

/-- One loss witness, common to the exact and ceiling classes. -/
theorem full_witness (full : Bool) (hr : 2 ≤ r) (hb : 16 ≤ b) (hh : 4 ≤ H)
    (small : H ≤ 8*b) (cap : H ≤ h) :
    ∃ d ∈ Losses full r b h, 1 ≤ d ∧ H^2 ≤ 1048576*b*d := by
  let k := half b H
  obtain ⟨lo,hi,fit⟩ := half_spec hb hh
  have comp : H ≤ 128*k := by
    have q := half_comp hb hh
    unfold k
    omega
  have ok : 2*k ≤ h := hi.trans cap
  have no := full_obstruction hr lo (show k+1 ≤ b by unfold k; omega)
  let d := dim (Full r b k) - (r+b)
  have more : extra b k+1 ≤ d := by unfold d k; omega
  refine ⟨d,full_mem hr (by omega) ok b full,by omega,?_⟩
  calc
    _ ≤ (128*k)^2 := Nat.pow_le_pow_left comp _
    _ = 16384*k^2 := by ring
    _ ≤ 16384*(64*b*(extra b k+1)) := Nat.mul_le_mul_left _ (extra_cost (by omega) k)
    _ = 1048576*b*(extra b k+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ more

theorem worst_lower (full : Bool) (hr : 2 ≤ r) (hb : 16 ≤ b)
    (hh : 4 ≤ H) (small : H ≤ 8*b) (cap : H ≤ h) :
    1 ≤ worst full r b h ∧ H^2 ≤ 1048576*b*worst full r b h := by
  obtain ⟨d,mem,one,sq⟩ := full_witness full hr hb hh small cap
  have bnd := le_worst (by omega) mem
  exact ⟨one.trans bnd,sq.trans (Nat.mul_le_mul_left _ bnd)⟩

#print axioms full_obstruction
#print axioms full_witness
#print axioms worst_lower
end
end LongChains
