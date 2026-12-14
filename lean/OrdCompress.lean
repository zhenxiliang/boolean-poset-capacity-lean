import OrdTable

/-!
# Correctness of the compressed rank search
-/
namespace OrdRanks
open Finset BooleanExtensions
noncomputable section
variable {m h N : ℕ}

def series (a : Fin h → ℕ) (j : ℕ) := if e : j < h then a ⟨j,e⟩ else 0

theorem D_series (a : Fin h → ℕ) : D a = (run (series a) h).1 := by
  rw [← D_run]
  congr 1
  ext i
  simp [series]

theorem same_run {a b : Fin h → ℕ} (eq : ∀ i s, step s (a i) = step s (b i))
    (k : ℕ) (hk : k ≤ h) : run (series a) k = run (series b) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run,run,ih (by omega)]
    simp only [series,dif_pos (show k < h by omega)]
    exact eq _ _

def Choice (m N : ℕ) (a : Fin (m+1) → ℕ) := (∀ i, 0 < a i) ∧
    (∀ i, a i ≤ bin m i) ∧ (∀ i, Candidate m (a i)) ∧ (∑ i, a i) ≤ N

theorem compress_profile {a : Fin (m+1) → ℕ} (p : Profile N a (bin m)) :
    ∃ b, Choice m N b ∧ run (series b) (m+1) = run (series a) (m+1) := by
  have per (i : Fin (m+1)) : a i ≤ 2^m := by
    rw [← bin_sum]
    exact (p.2.1 i).trans (single_le_sum (f := bin m) (fun _ _ => Nat.zero_le _) (mem_univ i))
  choose b pos le cand he using fun i => compress_layer (p.1 i) (per i)
  exact ⟨b,⟨pos,fun i => (le i).trans (p.2.1 i),cand,
    (sum_le_sum fun i _ => le i).trans_eq p.2.2⟩,same_run he _ le_rfl⟩

theorem compressed_G (l : m+1 ≤ N) (r : N ≤ 2^m) :
    IsGreatest {d | ∃ a, Choice m N a ∧ (run (series a) (m+1)).1 = d} (G N m) := by
  constructor
  · obtain ⟨a,p,e⟩ := G_spec l r
    obtain ⟨b,c,h⟩ := compress_profile p
    exact ⟨b,c,by rw [h,← D_series,e]⟩
  · rintro _ ⟨a,⟨p,c,_,u⟩,rfl⟩
    rw [← D_series]
    obtain ⟨b,q,v,e⟩ := grow_to c u (r.trans_eq (bin_sum m).symm)
    exact (D_mono q).trans (D_le_G ⟨fun i => (p i).trans_le (q i),v,e⟩)

theorem state_bound (a : ℕ → ℕ) (k : ℕ) (u : ∀ i < k, a i ≤ 2^m) :
    (run a k).1 ≤ k*(m+1) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    have v := ih (fun i l => u i (by omega))
    have b : bits (a k + 1) ≤ m+1 := by
      rw [bits_le,pow_succ]
      have p : 1 ≤ 2^m := Nat.pow_pos (by decide)
      have l := u k (by omega)
      omega
    rw [run,Nat.succ_mul]
    exact (min_le_right _ _).trans (Nat.add_le_add v b)

#print axioms D_run
#print axioms compressed_G
#print axioms state_bound
end
end OrdRanks
