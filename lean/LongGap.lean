import TenOpt

/-! Worst slacks of non-embeddable inputs at a fixed target dimension. -/
namespace Blocks
open BooleanExtensions Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {r m h : ℕ} {x C : ℝ}

def Psi (m h : ℕ) : ℝ := min (m:ℝ) ((h:ℝ)/√(m:ℝ)+(h:ℝ)^2/m)

def failed (r m h : ℕ) : Set ℝ :=
  {x | ∃ (P I : Type) (_ : PartialOrder P) (_ : Fintype P) (_ : Fintype I)
          (_ : Nonempty P) (A : Set P) (idx : A → I),
      Decomposition idx h ∧ rStar idx = r ∧ r+m < dim P ∧ x = Lambda idx}

def E (r m h : ℕ) : ℝ :=
  sSup (insert 0 ((fun x => (r:ℝ)+m - logb 2 x) '' failed r m h))

def Delta (r m h : ℕ) : ℝ :=
  sSup (insert 0 ((fun x => 1 - x/(2:ℝ)^(r+m)) '' failed r m h))

theorem failed_one (hx : x ∈ failed r m h) : 1 ≤ x := by
  obtain ⟨P,I,po,fp,fi,ne,A,i,_,_,_,rfl⟩ := hx
  have p : 1 ≤ Fintype.card P := Fintype.card_pos
  exact le_trans (by exact_mod_cast p) (sandwich i).1

theorem E_bdd (r m h : ℕ) :
    BddAbove (insert 0 ((fun x => (r:ℝ)+m - logb 2 x) '' failed r m h)) := by
  refine ⟨(r:ℝ)+m,?_⟩
  rintro _ (rfl|⟨x,hx,rfl⟩)
  · positivity
  · exact sub_le_self _ (logb_nonneg (by norm_num) (failed_one hx))

theorem Delta_bdd (r m h : ℕ) :
    BddAbove (insert 0 ((fun x => 1 - x/(2:ℝ)^(r+m)) '' failed r m h)) := by
  refine ⟨1,?_⟩
  rintro _ (rfl|⟨x,hx,rfl⟩)
  · norm_num
  · have p := failed_one hx
    exact sub_le_self _ (by positivity)

theorem E_nonneg (r m h : ℕ) : 0 ≤ E r m h :=
  le_csSup (E_bdd r m h) (.inl rfl)

theorem Delta_nonneg (r m h : ℕ) : 0 ≤ Delta r m h :=
  le_csSup (Delta_bdd r m h) (.inl rfl)

theorem gap_le_E (hx : x ∈ failed r m h) : (r:ℝ)+m - logb 2 x ≤ E r m h :=
  le_csSup (E_bdd r m h) (.inr ⟨x,hx,rfl⟩)

theorem fraction_le_Delta (hx : x ∈ failed r m h) :
    1 - x/(2:ℝ)^(r+m) ≤ Delta r m h :=
  le_csSup (Delta_bdd r m h) (.inr ⟨x,hx,rfl⟩)

theorem E_le (hc : 0 ≤ C) (bound : ∀ x ∈ failed r m h, (r:ℝ)+m - logb 2 x ≤ C) :
    E r m h ≤ C := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl|⟨x,hx,rfl⟩)
  · exact hc
  · exact bound x hx

theorem Delta_le (hc : 0 ≤ C) (bound : ∀ x ∈ failed r m h, 1-x/(2:ℝ)^(r+m) ≤ C) :
    Delta r m h ≤ C := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl|⟨x,hx,rfl⟩)
  · exact hc
  · exact bound x hx

theorem gap_log (r m : ℕ) (hx : 0 < x) :
    (r:ℝ)+m - logb 2 x = -log (x / (2:ℝ)^(r+m)) / log 2 := by
  rw [log_div hx.ne' (by positivity),log_pow,logb]
  have p : 0 < log 2 := log_pos (by norm_num)
  push_cast
  field_simp

#print axioms E_le
#print axioms Delta_le
#print axioms gap_log
end
end Blocks
