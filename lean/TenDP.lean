import OrdSearch

/-! Correctness of forward dynamic programming with minimum-mass pruning.
The witness of each minimum still has the original rank restrictions. -/
namespace OrdRanks
open Finset
set_option maxHeartbeats 1100000

abbrev Node := State × ℕ

def advance (x : Node) (a : ℕ) : Node := (step x.1 a,x.2+a)
def pare (T : Finset Node) := T.filter fun x => ∀ y ∈ T, x.1 = y.1 → x.2 ≤ y.2
def expand (T : Finset Node) (s : Finset ℕ) := T.biUnion fun x => s.image (advance x)
def rows (s : ℕ → Finset ℕ) : ℕ → Finset Node
  | 0 => {((0,0),0)}
  | k+1 => pare (expand (rows s k) (s k))

theorem keep_min {T : Finset Node} {x : Node} (h : x ∈ T) :
    ∃ y ∈ pare T, y.1=x.1 ∧ y.2 ≤ x.2 := by
  let U := T.filter fun y => y.1=x.1
  have a : x ∈ U := mem_filter.mpr ⟨h,rfl⟩
  obtain ⟨y,hy,min⟩ := exists_min_image U Prod.snd ⟨x,a⟩
  obtain ⟨e,k⟩ := mem_filter.mp hy
  exact ⟨y,mem_filter.mpr ⟨e,fun t ht p => min t (mem_filter.mpr ⟨ht,p.symm.trans k⟩)⟩,
    k,min x a⟩

theorem keep_unique {T : Finset Node} {x y} (a : x ∈ pare T) (b : y ∈ pare T)
    (eq : x.1=y.1) : x=y :=
  Prod.ext eq (le_antisymm ((mem_filter.mp a).2 _ (mem_filter.mp b).1 eq)
    ((mem_filter.mp b).2 _ (mem_filter.mp a).1 eq.symm))

theorem same_prefix {a b : ℕ → ℕ} {k : ℕ} (e : ∀ i < k, a i = b i) :
    run a k = run b k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run,run,ih (fun i h => e i (by omega)),e k (by omega)]

theorem rows_sound {s : ℕ → Finset ℕ} {k : ℕ} {x : Node} (h : x ∈ rows s k) :
    ∃ a : ℕ → ℕ, (∀ i < k,a i ∈ s i) ∧ x.1 = run a k ∧ x.2 = ∑ i ∈ range k, a i := by
  induction k generalizing x with
  | zero =>
    rw [rows,mem_singleton] at h
    exact ⟨fun _ => 0,fun _ q => (Nat.not_lt_zero _ q).elim,by rw [h];rfl,by simp [h]⟩
  | succ k ih =>
    rw [rows] at h
    obtain ⟨y,hy,hx⟩ := mem_biUnion.mp (mem_filter.mp h).1
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,r,e⟩ := ih hy
    let b := Function.update a k j
    have key : b k = j := Function.update_self _ _ _
    have pre (i : ℕ) (hi : i < k) : a i = b i := (Function.update_of_ne hi.ne _ _).symm
    refine ⟨b,?_,?_,?_⟩
    · intro i hi
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with eq|lt
      · rwa [eq,key]
      · rw [← pre i lt];exact ha i lt
    · simp only [advance,r,run,key,same_prefix pre]
    · simp only [advance,e,sum_range_succ,key]
      exact congrArg (· + j) (sum_congr rfl fun i hi => pre i (mem_range.mp hi))

theorem rows_dominate {s : ℕ → Finset ℕ} {k : ℕ} {a : ℕ → ℕ} (ha : ∀ i < k,a i ∈ s i) :
    ∃ x ∈ rows s k, x.1 = run a k ∧ x.2 ≤ ∑ i ∈ range k, a i := by
  induction k with
  | zero => exact ⟨((0,0),0),by simp [rows],rfl,by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,r,e⟩ := ih (fun i l => ha i (by omega))
    have g : advance x (a k) ∈ expand (rows s k) (s k) :=
      mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ (ha k (by omega))⟩
    obtain ⟨y,hy,eq,le⟩ := keep_min g
    refine ⟨y,hy,eq.trans ?_,le.trans ?_⟩
    · simp [advance,r,run]
    · rw [sum_range_succ]
      exact Nat.add_le_add_right e _

def scoreTable (s : ℕ → Finset ℕ) (k N : ℕ) :=
  ((rows s k).filter fun x => x.2 ≤ N).sup (fun x => x.1.1)

theorem dp_exact {N m : ℕ} (l : m+1 ≤ N) (u : N ≤ 2^m) (s : ℕ → Finset ℕ)
    (spec : ∀ i < m+1, ∀ a, a ∈ s i ↔ 0 < a ∧ a ≤ m.choose i ∧ Candidate m a) :
    scoreTable s (m+1) N = G N m := by
  obtain ⟨⟨a,ha,hx⟩,up⟩ := compressed_G l u
  apply le_antisymm
  · apply Finset.sup_le
    intro x h
    obtain ⟨r,e⟩ := mem_filter.mp h
    obtain ⟨v,hv,run',mass⟩ := rows_sound r
    let b : Fin (m+1) → ℕ := fun i => v i.val
    have k (i : Fin (m+1)) := (spec _ i.isLt _).mp (hv _ i.isLt)
    apply up
    refine ⟨b,⟨fun i => (k i).1,fun i => (k i).2.1,fun i => (k i).2.2,?_⟩,?_⟩
    · unfold b; rw [Fin.sum_univ_eq_sum_range,← mass]; exact e
    · rw [run',same_prefix (a:=series b) (b:=v) (k:=m+1)
        (fun i hi => by simp [series,hi,b])]
  · have p (i : ℕ) (hi : i < m+1) : series a i ∈ s i := by
      rw [series,dif_pos hi]
      exact (spec _ hi _).mpr ⟨ha.1 _,ha.2.1 _,ha.2.2.1 _⟩
    obtain ⟨y,hy,eq,z⟩ := rows_dominate p
    have le : y.2 ≤ N := z.trans (by
      have e := ha.2.2.2
      rw [sum_fin_eq_sum_range] at e
      exact e)
    rw [← hx,← eq]
    exact Finset.le_sup (s:=(rows s (m+1)).filter fun x => x.2 ≤ N) (f:=fun x => x.1.1) (mem_filter.mpr ⟨hy,le⟩)

def compressed (N m : ℕ) :=
  scoreTable (fun i => (candidates m).filter (fun a => 0 < a ∧ a ≤ m.choose i)) (m+1) N

theorem compute_G {N m : ℕ} (l : m+1 ≤ N) (u : N ≤ 2^m) :
    compressed N m = G N m := by
  apply dp_exact l u
  intro i _ a
  rw [mem_filter,candidate_mem]
  tauto

#print axioms compute_G
end OrdRanks
