import ProbHeightScale

/-! The uniform height estimate of Appendix A.2. The same radius is used
in both regimes, and the threshold and absolute constant are explicit. -/
namespace HeightRounding
open Finset Real BooleanExtensions Blocks
open Route (edge)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option exponentiation.threshold 512
variable {m M h H t : ℕ}

def fixedRadius (h : ℕ) := 400 * Nat.clog 2 (2*h)
def factor (H h : ℕ) := (H:ℝ) * logb 2 (2*(h:ℝ))

theorem fixed_large (h : ℕ) : (2*h)^400 ≤ 2^fixedRadius h := by
  rw [fixedRadius,Nat.mul_comm 400,pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _

private theorem factor_le (hh : 1 ≤ h) (hH : 1 ≤ H) :
    1 ≤ factor H h ∧ (H:ℝ) ≤ factor H h := by
  have a := (clog_bound hh).1
  have b : (1:ℝ) ≤ H := by exact_mod_cast hH
  exact ⟨one_le_mul_of_one_le_of_one_le b a,le_mul_of_one_le_right (by positivity) a⟩

private theorem dims (hh : 1 ≤ h) (hH : 1 ≤ H) (hm : 2^30 ≤ M)
    (split : m ≤ 4*M) (small : 10000*(factor H h/√(m:ℝ)) < 1) (mp : 0 < m) :
    fixedRadius h ≤ edge M ∧ gap (fixedRadius h) H + 30 + 2*edge M ≤ M ∧
    (2:ℝ)^M * (1-3292*(factor H h/√(m:ℝ))) ≤ (1-3/(M:ℝ))*volume M (gap (fixedRadius h) H) := by
  let t := fixedRadius h
  let s := gap t H
  let a := logb 2 (2*(h:ℝ))
  let K := factor H h
  have ha : 1 ≤ a := (clog_bound hh).1
  have k : 1 ≤ K := (factor_le hh hH).1
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have a1 : a ≤ K := le_mul_of_one_le_left (by linarith) h1
  have t1 : (t:ℝ) ≤ 800*a := by
    unfold t fixedRadius a
    push_cast
    linarith only [(clog_bound hh).2]
  have s1 : (s:ℝ)+46 ≤ 1646*K := by
    unfold s gap
    push_cast
    rw [Nat.cast_sub hH,Nat.cast_one]
    change (2:ℝ)*t*(H-1) + 46 ≤ 1646*(H*a)
    linarith only [mul_le_mul_of_nonneg_right t1 (Nat.cast_nonneg H : (0:ℝ) ≤ _),
      show 1 ≤ (H:ℝ)*a from k,Nat.cast_nonneg t (α:=ℝ)]
  have rp := sqrt_pos.mpr (Nat.cast_pos.mpr mp : (0:ℝ) < m)
  have big : (16:ℝ) ≤ M := by exact_mod_cast (show 16 ≤ M by omega)
  have rs : 4*√(M:ℝ) ≤ M := by nlinarith [sq_sqrt (Nat.cast_nonneg M : (0:ℝ) ≤ _)]
  have r := sqrt_factor split
  change 10000*(K/√(m:ℝ)) < 1 at small
  rw [←mul_div_assoc,div_lt_iff₀ rp] at small
  have tu : 4*t ≤ M := by exact_mod_cast (show 4*(t:ℝ) ≤ M by linarith)
  have su : 4*s ≤ M := by exact_mod_cast (show 4*(s:ℝ) ≤ M by linarith)
  have sp : s + 30 + 2*edge M ≤ M := by unfold edge;omega
  refine ⟨by unfold edge;omega,sp,?_⟩
  apply le_trans _ (rel_budget hm sp)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_left
  have rp' := sqrt_pos.mpr (show (0:ℝ) < M by linarith)
  rw [←mul_div_assoc,div_le_div_iff₀ rp' rp]
  linarith only [mul_le_mul s1 r rp.le (by linarith)]

variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I] [Nonempty P]
    {A : Set P} (idx : A → I) {g : P → Cube r}
    {w : I → (P → Cube r) → ℝ} {L : ℝ}

/-- Formula (A2) for all component sizes. The grids in this proof are
subdivided along both axes at each step. -/
theorem appendix_two (hd : Decomposition idx h) (hf : Feasible idx g w L)
    (height : ¬OrdRanks.HasChain A (H+1)) (hm : 2^33 ≤ m)
    (hH : 1 ≤ H) (Hh : H ≤ h)
    (cap : L ≤ (2:ℝ)^m * (1 - 10000*H*logb 2 (2*(h:ℝ))/√(m:ℝ))) :
    dim P ≤ r+m := by
  have hh : 1 ≤ h := hH.trans Hh
  have mp : 0 < m := by omega
  let x := factor H h / √(m:ℝ)
  have eq : (10000:ℝ)*H*logb 2 (2*(h:ℝ))/√(m:ℝ) = 10000*x := by
    unfold x factor; ring
  rw [eq] at cap
  have small : 10000*x < 1 := sub_pos.mp
    (pos_of_mul_pos_right ((load_pos idx hf).trans_le cap) (by positivity : (0:ℝ) ≤ 2^m))
  obtain ⟨kn,kh⟩ := factor_le hh hH
  have xp : 0 ≤ x := div_nonneg (by linarith) (by positivity)
  let t := fixedRadius h
  have bp := fixed_large h
  by_cases b : m ≤ (2*h)^48
  · obtain ⟨ht,sp,loss⟩ := dims hh hH (M:=m) (by omega) (by omega) small mp
    have a : 100*h*m^3 ≤ 2^t := by
      apply le_trans _ bp
      have a1 : 100*h ≤ (2*h)^8 := by
        rw [mul_pow]
        apply Nat.mul_le_mul (by norm_num)
        simpa using Nat.pow_le_pow_right hh (by decide : 1 ≤ 8)
      apply (Nat.mul_le_mul a1 (Nat.pow_le_pow_left b 3)).trans
      rw [←pow_mul,←pow_add]
      exact Nat.pow_le_pow_right (show 0 < 2*h by omega) (by decide)
    apply dim_le (packing idx hd hf height (by omega) hh ht a (by omega) _)
    exact cap.trans ((mul_le_mul_of_nonneg_left (by linarith : 1-10000*x ≤ 1-3292*x)
      (by positivity : (0:ℝ) ≤ 2^m)).trans loss)
  let n := m/3
  let M := m-2*n
  have e : m = M+(n+n) := by unfold M n;omega
  have sn : m ≤ 4*n := by unfold n;omega
  have sm : m ≤ 4*M := by unfold M n;omega
  have ml : 2^30 ≤ M := by omega
  obtain ⟨ht,sp,loss⟩ := dims hh hH ml sm small mp
  obtain ⟨d,hn,hn',hu,hu',hs⟩ := depth hh (le_of_not_ge b) sn
  obtain ⟨D⟩ := SymmetricChains.exists_partition (univ : Cube n)
  let C := Chains.chart D h H d hh
  obtain ⟨pa,base⟩ := chart_budget D mp sn hh Hh (d:=d) rfl hu hn hn' hu' hs kn kh small
  rw [e]
  apply C.pack idx hd hf height (by omega) hh Hh pa ht (bp.trans (size_lower _)) (by omega)
  let s := gap t H
  have ma : (2:ℝ)^M * (1-3292*x) ≤ volume M s := by
    apply loss.trans
    exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
  have z : L ≤ (2:ℝ)^M * 2^(n+n) * (1 - 10000*x) := by
    rw [←pow_add,←e]
    exact cap
  apply z.trans
  apply le_trans _ (mul_le_mul base ma (mul_nonneg (by positivity) (by linarith))
    ((mul_nonneg (by positivity) (by linarith : 0 ≤ 1-276*x)).trans base))
  have k : 1-10000*x ≤ (1-276*x)*(1-3292*x) := by nlinarith
  change _ ≤ 2^(n+n) * (1-276*x) * (2^M * (1-3292*x))
  linarith only [mul_le_mul_of_nonneg_left k (show 0 ≤ (2:ℝ)^M*2^(n+n) by positivity)]

#print axioms appendix_two
end
end HeightRounding
