import OrdHead

/-!
# Attaining the full joint spectrum for a fixed suffix
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {N m r d : ℕ}

def Joint (N r m d : ℕ) := ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
    Fintype.card P = N ∧ pre P m = r ∧ rho P = r+m ∧ dim P = d ∧ Height P (r+m+1)
def Relaxed (N r m d : ℕ) := ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
    Fintype.card P = N ∧ pre P m = r ∧ m ≤ rho P ∧ dim P = d

theorem realize_joint (s : r+m+1 ≤ N) (v : N ≤ 2^(r+m)) (l : r+m ≤ d)
    (u : d ≤ r + G (limitN N r m) m) : Joint N r m d := by
  have binvol : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have b : m+1 ≤ limitN N r m := by unfold limitN; omega
  obtain ⟨a,p,c,t,e⟩ := profile_for_value b (min_le_right _ _)
    (show m ≤ d-r by omega) (by omega)
  obtain ⟨w,hw⟩ := K_bottom p c
  let X := Head r (K a)
  have size : Fintype.card X ≤ N := by
    unfold X
    rw [card_head,card_K]
    unfold limitN at t
    omega
  let k := N - Fintype.card X
  have eq : Fintype.card X + k = N := by unfold k; omega
  have f : Into X (Target r m) := head_into r hw (feasible_iff.mp (K_feasible c))
  have g : Into (Pad X k) (Target r m) := Pad.extend f (by rw [eq,card_target]; exact v)
  have dx : dim X = d := by
    unfold X
    rw [head_dim r hw,dim_K p,e]
    omega
  have dp : dim (Pad X k) = d := by
    apply Eq.trans _ dx
    apply Pad.preserve_dim
    rw [eq,dx]
    exact v.trans (Nat.pow_le_pow_right (by decide) l)
  have ch : HasChain (Pad X k) (r+m+1) := by
    rw [Nat.add_assoc]
    exact Pad.chain (head_chain r (K_chain p))
  obtain ⟨ht,hr⟩ := height_of_chain ch (feasible_iff.mpr (g.trans merge))
  have pre_eq : pre (Pad X k) m = r := by
    have := pre_le g
    have := rho_pre (Pad X k) m
    omega
  exact ⟨Pad X k,inferInstance,inferInstance,Pad.card_pad.trans eq,pre_eq,hr,dp,ht⟩

theorem relaxed_of_joint (t : Joint N r m d) : Relaxed N r m d := by
  obtain ⟨P,i,o,c,p,a,b,_⟩ := t
  exact ⟨P,i,o,c,p,by omega,b⟩

theorem relaxed_bounds (pn : 0 < N) (t : Relaxed N r m d) :
    r+m+1 ≤ N ∧ N ≤ 2^(r+m) ∧ r+m ≤ d ∧ d ≤ r + G (limitN N r m) m := by
  obtain ⟨P,i,o,rfl,rfl,h,rfl⟩ := t
  have l := pre_lower (h.trans (rho_le_dim P))
  have c := dim_lt_size P
  have s : pre P m + m + 1 ≤ Fintype.card P := by omega
  have v := volume (rho_iff.mp (rho_pre P m))
  exact ⟨s,v,l,suffix_upper s⟩

/-- (8a) and the strengthening (R1). Both classes have the same spectrum,
including the witnesses with maximal possible height. -/
theorem joint_spectrum (pn : 0 < N) :
    (Relaxed N r m d ↔ Joint N r m d) ∧
    (Relaxed N r m d ↔ r+m+1 ≤ N ∧ N ≤ 2^(r+m) ∧
      r+m ≤ d ∧ d ≤ r + G (limitN N r m) m) := by
  have lift (u : r+m+1 ≤ N ∧ N ≤ 2^(r+m) ∧ r+m ≤ d ∧ d ≤ r+G (limitN N r m) m) :=
    realize_joint u.1 u.2.1 u.2.2.1 u.2.2.2
  exact ⟨⟨fun t => lift (relaxed_bounds pn t),relaxed_of_joint⟩,
    ⟨relaxed_bounds pn,fun u => relaxed_of_joint (lift u)⟩⟩

theorem joint_error (s : r+m+1 ≤ N) (v : N ≤ 2^(r+m)) :
    IsLeast {k : ℕ | ∀ d, Relaxed N r m d → d ≤ r+m+k} (G (limitN N r m) m - m) := by
  constructor
  · intro d t
    have := (relaxed_bounds (by omega) t).2.2.2
    omega
  intro k f
  have b : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have z := lower_G (m := m) (N := limitN N r m) (by unfold limitN; omega) (min_le_right _ _)
  have e := f _ (relaxed_of_joint (realize_joint s v (Nat.add_le_add_left z r) le_rfl))
  omega

#print axioms joint_spectrum
#print axioms joint_error
end
end OrdRanks
