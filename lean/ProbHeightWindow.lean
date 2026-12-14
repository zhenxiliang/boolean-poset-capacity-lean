import ProbTail
import ProbBirkhoff
import TenAssign
import OrdHeight
import Mathlib.Logic.Equiv.Fintype

/-! Uniform permutation intervals for Appendix A. -/
namespace HeightRounding
open Finset BooleanExtensions TestRounding
open scoped Classical
noncomputable section
variable {m k t : ℕ}

abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)
def size (t : ℕ) := (2*t).choose t

theorem size_lower (t : ℕ) : 2^t ≤ size t := by
  induction t with
  | zero => simp [size]
  | succ t ih =>
    have e := Nat.choose_succ_succ' (2*t+1) t
    have a := Nat.choose_le_choose t (show 2*t ≤ 2*t+1 by omega)
    have b := Nat.choose_symm (n:=2*t+1) (k:=t) (by omega)
    rw [show 2*t+1-t=t+1 by omega] at b
    unfold size at *
    rw [pow_succ,show 2*(t+1)=2*t+1+1 by omega]
    omega

theorem size_pos (t : ℕ) : (0:ℝ) < size t :=
  Nat.cast_pos.mpr ((by positivity : 0 < 2^t).trans_le (size_lower t))

def prefixSet (σ : Perm m) (i : ℕ) := (OrdRanks.first m i).map σ.toEmbedding

theorem pre_card (σ : Perm m) (h : k ≤ m) : (prefixSet σ k).card = k :=
  (card_map _).trans (OrdRanks.card_first h)

theorem pre_mono (σ : Perm m) : Monotone (prefixSet σ) := by
  intro i j le
  apply map_subset_map.mpr
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 le⟩

def allowed (k t : ℕ) (σ : Perm m) (Y : Cube m) : Prop :=
  (prefixSet σ (k-t) ⊆ Y ∧ Y.card = k) ∧ Y ⊆ prefixSet σ (k+t)

def share (k t : ℕ) (σ : Perm m) (Y : Cube m) : ℝ :=
  if allowed k t σ Y then 1 / (size t:ℝ) else 0

theorem share_range (k t : ℕ) (σ : Perm m) (Y : Cube m) :
    0 ≤ share k t σ Y ∧ share k t σ Y ≤ 1 / (size t:ℝ) := by
  unfold share
  split <;> constructor <;> first | exact le_rfl | positivity

theorem share_mass (lo : t ≤ k) (hi : k+t ≤ m) (σ : Perm m) :
    ∑ Y, share k t σ Y = 1 := by
  have eq : (univ.filter fun Y : Cube m => allowed k t σ Y).card = size t := by
    have e := Route.interval_count (prefixSet σ (k-t)) (prefixSet σ (k+t))
      (pre_mono σ (by omega)) (k:=k) (by rw [pre_card _ (by omega)];omega)
    rw [pre_card _ hi,pre_card _ (by omega),show k+t-(k-t) = 2*t by omega,
      show k-(k-t) = t by omega] at e
    unfold allowed
    convert e using 1
    congr 1
    ext Z
    simp
  unfold share
  rw [←sum_filter,sum_const,nsmul_eq_mul,eq]
  exact mul_one_div_cancel (size_pos t).ne'

theorem share_order {k' : ℕ} {Y Z : Cube m} {σ : Perm m}
    (hY : 0 < share k t σ Y) (hZ : 0 < share k' t σ Z) (gap : k+2*t ≤ k') :
    Y ⊆ Z := by
  unfold share at *
  split at hY <;> [skip; linarith]
  split at hZ <;> [skip; linarith]
  rename_i y z
  exact y.2.trans ((pre_mono σ (show k+t ≤ k'-t by omega)).trans z.1.1)

theorem share_card {σ : Perm m} {Y : Cube m} (h : 0 < share k t σ Y) : Y.card = k := by
  unfold share at h
  split at h
  · exact (by assumption : allowed k t σ Y).1.2
  · linarith

def fair (X : Type) [Fintype X] [Nonempty X] : Law X where
  w _ := 1 / Fintype.card X
  nn _ := by positivity
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_pos.mpr Fintype.card_pos).ne'

theorem transitive {Y Z : Cube m} (h : Y.card = Z.card) :
    ∃ τ : Perm m, Y.map τ.toEmbedding = Z := by
  let e : ↥Y ≃ ↥Z := Fintype.equivOfCardEq (by simpa)
  refine ⟨e.extendSubtype,eq_of_subset_of_card_le ?_ (by rw [card_map,h])⟩
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
  exact e.extendSubtype_mem _ hx

theorem share_invariant (k t : ℕ) (σ τ : Perm m) (Y : Cube m) :
    share k t (τ*σ) (Y.map τ.toEmbedding) = share k t σ Y := by
  have map (l : ℕ) : prefixSet (τ*σ) l = (prefixSet σ l).map τ.toEmbedding := by
    rw [prefixSet,prefixSet,map_map]
    rfl
  simp [share,allowed,map]

theorem same_mean (k t : ℕ) {Y Z : Cube m} (h : Y.card = Z.card) :
    (fair (Perm m)).avg (fun σ => share k t σ Y) =
    (fair (Perm m)).avg (fun σ => share k t σ Z) := by
  obtain ⟨τ,rfl⟩ := transitive h
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  change _ = 1 / (Fintype.card (Perm m):ℝ) * share k t (τ*σ) _
  rw [share_invariant]
  rfl

/-- The expected share for a fixed suffix depends only on its rank. -/
theorem share_average (lo : t ≤ k) (hi : k+t ≤ m) (Y : Cube m) :
    (fair (Perm m)).avg (fun σ => share k t σ Y) =
      if k = Y.card then 1 / (m.choose Y.card:ℝ) else 0 := by
  let P := fair (Perm m)
  let F := fun Z : Cube m => P.avg fun σ => share k t σ Z
  have zero (Z : Cube m) (h : k ≠ Z.card) : F Z = 0 := by
    have eq : (fun σ => share k t σ Z) = fun _ => 0 := by
      funext σ
      exact if_neg (fun u => h u.1.2.symm)
    unfold F
    rw [eq,Law.avg_const]
  change F Y = _
  split
  · rename_i h
    let S := powersetCard k (univ : Cube m)
    have mass : ∑ Z ∈ S, F Z = 1 := by
      rw [sum_subset (subset_univ _)]
      · unfold F
        rw [←Law.avg_sum P (fun Z σ => share k t σ Z)]
        simp [share_mass lo hi]
      · intro Z _ hz
        exact zero _ (fun e => hz (mem_powersetCard.mpr ⟨subset_univ _,e.symm⟩))
    have e : ∑ Z ∈ S, F Z = ∑ _Z ∈ S, F Y :=
      sum_congr rfl fun Z hz => same_mean k t ((mem_powersetCard.mp hz).2.trans h)
    rw [e,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin] at mass
    rw [←h,eq_div_iff (Nat.cast_pos.mpr (Nat.choose_pos (by omega : k ≤ m)) : (0:ℝ) < _).ne',
      mul_comm]
    exact mass
  · exact zero Y (by assumption)

end
end HeightRounding
