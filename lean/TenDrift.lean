import TenPaint

open TestRounding Finset BooleanExtensions SymmetricChains Slots
open scoped Classical
noncomputable section
namespace Moment
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] {N q l r : ℕ} {P : Cube N → Law (Option I)} {i : I}

def stepError (i : I) (q l r : ℕ) (z : Cube N → Option I) :=
  let W := edge (some i) (up r) (down l) (coeff N q l r) (decide (r = l+1)) z
  discrepancy (layer N l) (layer N r) (some i) z W +
  discrepancy (layer N r) (layer N l) (some i) z (fun y x => W x y)

omit [Fintype I] in
theorem stepError_nn (i : I) (q l r) (z : Cube N → Option I) :
    0 ≤ stepError i q l r z := add_nonneg (disc_nn _ _ _ _ _) (disc_nn _ _ _ _ _)

omit [Fintype I] in
theorem protects (i : I) (hq : 0 < q) (lr : l < r) (rn : r ≤ N)
    (z : Cube N → Option I) :
    Defect (painted z i l) (painted z i r) (stepError i q l r z) := by
  apply as_defect _ _ _ _ _ (edge_pos _ _ _ (rates hq lr rn).1 _ _)
  intro x y nz
  obtain ⟨u,v⟩ := edge_active nz
  exact ⟨(mem_filter.mp u).2,v⟩

scoped instance sampleSpace (N : ℕ) (I : Type) [Fintype I] : Fintype (Cube N → Option I) :=
  letI : DecidableEq (Cube N) := fun x y => Classical.propDecidable (x=y)
  Pi.instFintype

theorem step_mean (hm : 32 ≤ N) (hq : 0 < q)
    (x : Painted P i q l) (y : Painted P i q r) (lr : l < r) :
    (joint P).avg (stepError i q l r) ≤ 2 * width N * (price q/N) := by
  let w := coeff N q l r
  let u := (some i)
  let flag := decide (r=l+1)
  let L := layer N l
  let R := layer N r
  let W := edge (V:=Cube N) u (up r) (down l) w flag
  let Y := edge (V:=Cube N) u (down l) (up r) w flag
  have rn : r ≤ N := by have := y.high;omega
  have ln := lr.le.trans rn
  obtain ⟨wp,a,b⟩ := rates hq lr rn
  have d := deg_bound wp hq (prob_floor hq rn) a
  have e := deg_bound wp hq (prob_floor hq ln) b
  have norm : ∀ X ∈ L, w*((up r X).card:ℝ)*prob N q r = 1 :=
    fun X h => by rw [up_size lr.le h];exact a
  have rev : ∀ X ∈ R, w*((down l X).card:ℝ)*prob N q l = 1 :=
    fun X h => by rw [down_size h];exact b
  have near (_h : flag = true) : w*N ≤ 8*q := near_bound wp hm y.high lr d
  have far (h : flag = false) : w*(N:ℝ)^2 ≤ 128*q := by
    have ne : r ≠ l+1 := of_decide_eq_false h
    exact far_bound wp hm y.high (by omega) d
  have U : ∀ X ∈ L, up r X ⊆ R := fun _ _ => filter_subset _ _
  have D : ∀ X ∈ R, down l X ⊆ L := fun _ _ => filter_subset _ _
  have dis : Disjoint L R := disjoint_left.mpr fun X h g =>
    lr.ne ((mem_layer.mp h).symm.trans (mem_layer.mp g))
  have np : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have qp : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have f : (joint P).avg (fun z => discrepancy L R u z (W z)) ≤ L.card*(price q/N) :=
    row_error U D dis x.on_level y.on_level norm rev
      (by unfold prob;positivity) x.le wp np qp (fun X h => by rw [up_size lr.le h];exact d)
      flag (fun h => ⟨near h,fun X hX Y hY xy => by
        convert codeg_down (of_decide_eq_true h) X hX Y hY xy using 4⟩) far
  have g : (joint P).avg (fun z => discrepancy R L u z (Y z)) ≤ R.card*(price q/N) :=
    row_error D U dis.symm y.on_level x.on_level rev norm
      (by unfold prob;positivity) y.le wp np qp (fun X h => by rw [down_size h];exact e)
      flag (fun h => ⟨near h,fun X hX Y hY xy => by
        convert codeg_up (of_decide_eq_true h) X hX Y hY xy using 4⟩) far
  have rhs (z) : discrepancy R L u z (fun y x => W z x y) = discrepancy R L u z (Y z) := by
    apply sum_congr rfl
    intro t ht
    have a : ∑ s ∈ L,W z s t = ∑ s ∈ L,Y z t s := by
      apply sum_congr rfl
      intro s hs
      exact flip_edge (A:=up r) (B:=down l) (x:=s) (y:=t)
        (by change s ∈ layer N l at hs;change t ∈ layer N r at ht
            simp only [up,down,mem_filter,hs,ht,true_and]) _ _ _ _
    dsimp only
    rw [a]
  have eq : stepError (N:=N) i q l r = fun z =>
      discrepancy L R u z (W z) + discrepancy R L u z (Y z) := by
    funext z
    exact congrArg (_+·) (rhs z)
  rw [eq,Law.avg_add]
  apply (add_le_add f g).trans
  have ll : L.card ≤ width N := by rw [layer_size];exact Nat.choose_le_middle _ _
  have rr : R.card ≤ width N := by rw [layer_size];exact Nat.choose_le_middle _ _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show L.card+R.card ≤ 2*width N by omega))
    (div_nonneg (price_pos _ qp.le).le np.le)

theorem head_mean (hm : 32 ≤ N) (hq : 0 < q) (x : Painted P i q l) :
    (joint P).avg (fun z => |(painted z i l).card - (width N:ℝ)/q|) ≤
      2*(q:ℝ)*width N/N := by
  have np : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have qp : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have wp := width_pos N
  have cp : (0:ℝ) < N.choose l := Nat.cast_pos.mpr
    (Nat.choose_pos (by have := x.high;omega))
  have w2 : (N:ℝ)^2 ≤ width N := by
    have t : 3 ≤ N/2 := by omega
    have b : (N-2)^3 ≤ Nat.factorial 3 * width N := by
      have a := Nat.pow_sub_le_descFactorial N 3
      rw [Nat.descFactorial_eq_factorial_mul_choose,show N+1-3 = N-2 by omega] at a
      exact a.trans (Nat.mul_le_mul_left _ (Nat.choose_le_middle _ _))
    have a : N^2 ≤ width N := by
      have u := Nat.pow_le_pow_left (show N ≤ 2*(N-2) by omega) 2
      rw [show Nat.factorial 3=6 by decide] at b
      nlinarith [Nat.mul_le_mul_right ((N-2)^2) (show 24 ≤ N-2 by omega)]
    exact_mod_cast a
  let c := (width N:ℝ)/q
  have cp' : 0 < c := by unfold c;positivity
  have h : 1/c*(layer N l).card*prob N q l = 1 := by
    rw [layer_size,prob]
    change 1/c*_*(c/_) = 1
    field_simp
  have b := var P _ x.on_level h
  have a := abs_bound _ _ (1/N) (by positivity) b
  have e (z : Cube N → Option I) :
      |((painted z i l).card:ℝ)-c| = c * |diff (some i) (layer N l) (1/c) z| := by
    have t : ∑ X ∈ layer N l, label (some i) z X = ((painted z i l).card:ℝ) := by
      have e := sum_boole (α:=ℝ) (fun X => z X = some i) (layer N l)
      rw [layer,filter_filter] at e
      unfold label layer painted
      convert e using 1
      apply sum_congr rfl
      intro X _
      by_cases a : z X = some i <;> simp [a]
    rw [diff,t,← (congrArg (fun x => x * |1/c*((painted z i l).card:ℝ)-1|) (abs_of_pos cp'))]
    rw [← abs_mul]
    congr 1
    field_simp
  change (joint P).avg (fun z => |((painted z i l).card:ℝ)-c|) ≤ _
  simp only [e, Law.avg_scale]
  apply le_trans (mul_le_mul_of_nonneg_left a cp'.le)
  have o : c * (1/c / (1/(N:ℝ))) = N := by field_simp
  rw [mul_add,o,mul_one_div,le_div_iff₀ np,add_mul,div_mul_cancel₀ _ np.ne']
  have v : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hc : c ≤ width N := div_le_self wp.le v
  nlinarith [
    mul_le_mul_of_nonneg_right v wp.le]
end Moment
