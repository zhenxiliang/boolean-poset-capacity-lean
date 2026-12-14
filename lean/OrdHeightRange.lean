import OrdBuild

/-!
# Exact dimension spectrum at height h
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {N h d : ℕ}

theorem achieve_F (p : 0 < h) (l : h < N) : ∃ n ≤ N, Achieve h n (F N h) := by
  rw [F,if_neg l.ne']
  by_cases u : 3*h ≤ N
  · exact achieve_large p u
  have b : (N-h)/h < 2 := (Nat.div_lt_iff_lt_mul p).mpr (by omega)
  have s : slope N h = 1 := by
    unfold slope
    generalize (N-h)/h = x at b ⊢
    rcases (show x = 0 ∨ x = 1 by omega) with e|e <;> simp [e]
  rw [s,one_mul,pow_one]
  exact ⟨N,le_rfl,achieve_small l (by omega)⟩

theorem top_profile (p : 0 < h) (l : h ≤ N) :
    ∃ a : Fin h → ℕ, (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ N ∧ D a = F N h := by
  rcases l.eq_or_lt with rfl|l
  · cases h with
    | zero => omega
    | succ h =>
      let a : Fin (h+1) → ℕ := fun _ => 1
      have z : ∑ i, a i = h+1 := by simp [a]
      have u := height_D_le a (fun _ => Nat.zero_lt_one) z
      exact ⟨a,fun _ => Nat.zero_lt_one,z.le,le_antisymm u (by simpa [F] using
        (D_lower (a := a) (fun _ => Nat.zero_lt_one)))⟩
  obtain ⟨n,b,e,a,pa,sa,ra⟩ := achieve_F p l
  refine ⟨fun i => a i,fun i => pa i i.isLt,?_,?_⟩
  · rw [Fin.sum_univ_eq_sum_range,sa]; exact b
  rw [D_run,ra]

theorem height_witness (p : 0 < h) (l : h ≤ N) :
    ∃ a : Fin h → ℕ, (∀ i, 0 < a i) ∧ (∑ i, a i) = N ∧ D a = F N h := by
  obtain ⟨a,pa,size,e⟩ := top_profile p l
  have big : N ≤ ∑ _i : Fin h, N := by
    simpa using Nat.mul_le_mul_right N (show 1 ≤ h from p)
  have le (i : Fin h) : a i ≤ N :=
    (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans size
  obtain ⟨b,ab,_,u⟩ := grow_to (b := fun _ => N) le size big
  have pb (i : Fin h) : 0 < b i := (pa i).trans_le (ab i)
  exact ⟨b,pb,u,le_antisymm (height_D_le b pb u) (e ▸ D_mono ab)⟩

theorem pad_height {a : Fin h → ℕ} (p : ∀ i, 0 < a i) (ph : 0 < h) (k : ℕ) :
    Height (Pad (K a) k) h := by
  let t : Pad (K a) k → Fin h
    | .point x => x.level
    | .extra _ => ⟨0,ph⟩
  have ht : StrictMono t := by
    intro x y l
    rw [lt_iff_le_not_le] at l
    change Pad.rel x y ∧ ¬Pad.rel y x at l
    cases x <;> cases y <;> simp only [Pad.rel] at l
    · exact K_lt.mp (lt_iff_le_not_le.mpr l)
    · exact l.1.elim
    · exact l.1.elim
    · exact (l.2 l.1.symm).elim
  exact ⟨Pad.chain (K_chain p),fun c => by have := chain_le ht c; omega⟩

def AtSizeHeight (N h d : ℕ) := ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
    Fintype.card P = N ∧ Height P h ∧ dim P = d

theorem height_realize (l : h+1 ≤ N) (s : h ≤ d) (b : N ≤ 2^d) (u : d ≤ F N (h+1)) :
    AtSizeHeight N (h+1) d := by
  obtain ⟨a,p,c,e⟩ := top_profile (Nat.succ_pos _) l
  obtain ⟨t,pt,lt,eq⟩ := intermediate p s (u.trans_eq e.symm)
  have n : Fintype.card (K t) ≤ N := by
    rw [card_K]
    exact (sum_le_sum (fun i _ => lt i)).trans c
  let k := N - Fintype.card (K t)
  have z : Fintype.card (K t) + k = N := by unfold k; omega
  have v : Fintype.card (K t) + k ≤ 2^(dim (K t)) := by rwa [z,dim_K pt,eq]
  exact ⟨Pad (K t) k,inferInstance,inferInstance,Pad.card_pad.trans z,
    pad_height pt (Nat.succ_pos _) k,by rw [Pad.preserve_dim v,dim_K pt,eq]⟩

/-- Formula (9) and all intermediate integer dimensions. -/
theorem height_spectrum (ph : 0 < h) :
    AtSizeHeight N h d ↔ h ≤ N ∧ max (bits N) (h-1) ≤ d ∧ d ≤ F N h := by
  cases h with
  | zero => omega
  | succ h =>
    constructor
    · rintro ⟨P,f,o,rfl,c,rfl⟩
      obtain ⟨x,hx⟩ := c.1
      have l : h+1 ≤ Fintype.card P := by
        simpa using Fintype.card_le_of_injective _ hx.injective
      have s := (chain_rho c.1).trans (rho_le_dim P)
      exact ⟨l,max_le (bits_le.mpr (volume (feasible_dim P))) s,height_upper c⟩
    rintro ⟨l,s,u⟩
    obtain ⟨b,z⟩ := max_le_iff.mp s
    exact height_realize l z (bits_le.mp b) u

theorem height_maximum (ph : 0 < h) (s : h ≤ N) :
    IsGreatest {d | AtSizeHeight N h d} (F N h) := by
  obtain ⟨a,p,c,e⟩ := height_witness ph s
  have ht : Height (K a) h := ⟨K_chain p,fun z =>
    (Nat.not_succ_le_self h) (chain_le (t := K.level) (fun _ _ l => K_lt.mp l) z)⟩
  exact ⟨⟨K a,inferInstance,inferInstance,(card_K a).trans c,ht,(dim_K p).trans e⟩,
    fun _ u => ((height_spectrum ph).mp u).2.2⟩

#print axioms height_spectrum
#print axioms height_maximum
end
end OrdRanks
