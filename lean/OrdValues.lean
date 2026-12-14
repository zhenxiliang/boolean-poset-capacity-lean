import OrdFill

/-!
# Interpolating between the unit layers and an extremal profile
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {m N h d : ℕ} {a b : Fin h → ℕ}

theorem grow_to (le : ∀ i, a i ≤ b i) (l : ∑ i, a i ≤ N) (r : N ≤ ∑ i, b i) :
    ∃ c : Fin h → ℕ, (∀ i, a i ≤ c i) ∧ (∀ i, c i ≤ b i) ∧ ∑ i, c i = N := by
  induction N, l using Nat.le_induction with
  | base => exact ⟨a,fun _ => le_rfl,le,rfl⟩
  | succ n _ ih =>
    obtain ⟨c,lc,rc,sc⟩ := ih (by omega)
    obtain ⟨i,li⟩ : ∃ i, c i < b i := by
      by_contra! h
      have := sum_le_sum (s := univ) (fun j _ => h j)
      omega
    refine ⟨fun j => c j + if j = i then 1 else 0,fun j => (lc j).trans
      (Nat.le_add_right _ _),?_,?_⟩
    · intro j
      dsimp only
      split
      · subst j; exact li
      exact rc j
    · rw [sum_add_distrib,sc]
      simp

theorem profile_exists (p : ∀ i, 0 < b i) (l : h ≤ N) (r : N ≤ ∑ i, b i) :
    ∃ a, Profile N a b := by
  obtain ⟨a,ha,hb,e⟩ := grow_to (a := fun _ => 1) p (by simpa) r
  exact ⟨a,ha,hb,e⟩

theorem G_spec (l : m+1 ≤ N) (r : N ≤ 2^m) :
    ∃ a, Profile N a (bin m) ∧ D a = G N m := by
  obtain ⟨a,p⟩ := profile_exists (bin_pos m) l (r.trans_eq (bin_sum _).symm)
  obtain ⟨u,hu,e⟩ := exists_mem_eq_sup (profiles N (bin m)) ⟨a,mem_profiles.mpr p⟩ D
  exact ⟨u,mem_profiles.mp hu,e.symm⟩

theorem D_mono (le : ∀ i, a i ≤ b i) : D a ≤ D b := by
  obtain ⟨o,ho⟩ := D_spec b
  rw [← ho]
  exact (D_le a o).trans (sum_le_sum (fun i _ =>
    Nat.clog_mono_right _ (Nat.add_le_add_right (le i) _)))

theorem G_mono {M : ℕ} (l : m+1 ≤ M) (s : M ≤ N) (r : N ≤ 2^m) :
    G M m ≤ G N m := by
  obtain ⟨a,⟨p,c,t⟩,e⟩ := G_spec l (s.trans r)
  obtain ⟨b,ab,bc,u⟩ := grow_to c (t.le.trans s) (r.trans_eq (bin_sum _).symm)
  exact e ▸ (D_mono ab).trans (D_le_G ⟨fun i => (p i).trans_le (ab i),bc,u⟩)

theorem G_full (m : ℕ) : G (2^m) m = D (bin m) := by
  obtain ⟨a,u,e⟩ := G_spec (show m+1 ≤ 2^m from Nat.lt_two_pow_self) le_rfl
  exact le_antisymm (e ▸ D_mono u.2.1) (D_le_G ⟨bin_pos _,fun _ => le_rfl,bin_sum _⟩)

theorem clog_step {j k : ℕ} (le : j ≤ k) : Nat.clog 2 k + j ≤ Nat.clog 2 j + k := by
  induction k, le using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have l : Nat.clog 2 (k+1) ≤ Nat.clog 2 k + 1 := by
      rw [← Nat.le_pow_iff_clog_le (by decide),pow_succ]
      have q := Nat.le_pow_clog (by decide : 1 < 2) k
      have p : 0 < 2^(Nat.clog 2 k) := Nat.pow_pos (by decide)
      omega
    omega

theorem D_step (le : ∀ i, a i ≤ b i) :
    D b + ∑ i, a i ≤ D a + ∑ i, b i := by
  obtain ⟨o,e⟩ := D_spec a
  rw [← e]
  apply le_trans (Nat.add_le_add_right (D_le b o) _)
  unfold cost
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold width
  have := clog_step (Nat.add_le_add_right (le i) (indeg o i))
  omega

theorem D_lower {a : Fin (m+1) → ℕ} (p : ∀ i, 0 < a i) : m ≤ D a :=
  ((chain_rho (K_chain p)).trans (rho_le_dim _)).trans_eq (dim_K p)

theorem intermediate {a : Fin (m+1) → ℕ} (p : ∀ i, 0 < a i) (l : m ≤ d) (r : d ≤ D a) :
    ∃ b : Fin (m+1) → ℕ, (∀ i, 0 < b i) ∧ (∀ i, b i ≤ a i) ∧ D b = d := by
  suffices step : ∀ n : ℕ, ∀ c : Fin (m+1) → ℕ, (∀ i, 0 < c i) →
      (∑ i, c i) = n → d ≤ D c →
      ∃ b, (∀ i, 0 < b i) ∧ (∀ i, b i ≤ c i) ∧ D b = d from step _ a p rfl r
  intro n
  induction n with
  | zero =>
    intro c pc sc _
    have := single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ (0 : Fin (m+1)))
    have := pc 0
    omega
  | succ n ih =>
    intro c pc sc rc
    by_cases e : D c = d
    · exact ⟨c,pc,fun _ => le_rfl,e⟩
    have dimc := dim_lt_size (K c)
    rw [card_K,dim_K pc,sc] at dimc
    obtain ⟨u,q,v,t⟩ := profile_exists pc (show m+1 ≤ n by omega) (by omega : n ≤ ∑ i, c i)
    have k := D_step v
    rw [t,sc] at k
    obtain ⟨b,pb,lb,db⟩ := ih u q t (by omega)
    exact ⟨b,pb,fun i => (lb i).trans (v i),db⟩

theorem profile_for_value (s : m+1 ≤ N) (v : N ≤ 2^m) (l : m ≤ d) (r : d ≤ G N m) :
    ∃ a : Fin (m+1) → ℕ, (∀ i, 0 < a i) ∧ (∀ i, a i ≤ bin m i) ∧
      (∑ i, a i) ≤ N ∧ D a = d := by
  obtain ⟨b,⟨p,c,t⟩,e⟩ := G_spec s v
  obtain ⟨a,q,u,k⟩ := intermediate p l (r.trans_eq e.symm)
  exact ⟨a,q,fun i => (u i).trans (c i),(sum_le_sum fun i _ => u i).trans_eq t,k⟩

#print axioms G_full
#print axioms profile_for_value
end
end OrdRanks
