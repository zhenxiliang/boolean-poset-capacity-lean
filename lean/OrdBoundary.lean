import OrdAmplify
import OrdSchedule

/-!
# End cases of the rank and suffix spectra
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {m N d : ℕ}

theorem zero_dim (e : Fintype.card P = 0) : dim P = 0 ∧ rho P = 0 := by
  have := dim_lt_size P
  have := rho_le_dim P
  omega

theorem cube_exact (m : ℕ) : rho (Cube m) = m ∧ dim (Cube m) = m := by
  have l := volume (rho_spec (Cube m))
  rw [Fintype.card_finset,Fintype.card_fin,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at l
  have r := dim_le (P := Cube m) (n := m) ⟨id,Function.injective_id,fun _ _ h => h⟩
  have := rho_le_dim (Cube m)
  omega

theorem forced_cube (t : Cube m → Fin (m+1)) (h : StrictMono t) (X : Cube m) :
    (t X).val = X.card := by
  have low (f : Cube m → Fin (m+1)) (hf : StrictMono f) (s : Cube m) :
      s.card ≤ (f s).val := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ne ih =>
      rw [card_insert_of_not_mem ne]
      have l := hf (show s < insert a s from
        lt_of_le_of_ne (subset_insert _ _) (fun e => ne (e.symm ▸ mem_insert_self a s)))
      omega
  let g : Cube m → Fin (m+1) := fun s => ⟨m-(t sᶜ).val,by omega⟩
  have mono : StrictMono g := by
    intro a b l
    have r := h (show bᶜ < aᶜ from lt_of_le_of_ne (compl_le_compl l.le)
      (fun e => l.ne (compl_injective e.symm)))
    simp only [g,Fin.lt_def]
    omega
  have u := low g mono Xᶜ
  simp only [g,compl_compl,card_compl,Fintype.card_fin] at u
  have p := low t h X
  omega

theorem forced_full (t : T m → Fin (m+1)) (h : StrictMono t) (x : T m) : t x = x.level := by
  let f : Fin (m+1) → T m := fun i =>
    if x.level = i then x else ⟨i,⟨0,bin_pos _ _⟩⟩
  have e (i) : (f i).level = i := by unfold f; split; assumption; rfl
  have l : StrictMono (t ∘ f) := fun i j z => h (K_lt.mpr (by rw [e,e]; exact z))
  have u : t (f x.level) = x.level := le_antisymm (l.le_id _) (l.id_le _)
  simpa [f] using u

theorem small_full (h : m ≤ 2) : D (bin m) = m := by
  change D (fun i : Fin (m+1) => m.choose i) = _
  rw [D_run (Nat.choose m)]
  have b₄ : bits 4 = 2 := bits_pow 2
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl|rfl|rfl <;>
    simp [run,step,b₄,Nat.choose_succ_succ,Nat.choose_zero_right,Nat.choose_self]

theorem full_three : D (bin 3) = 5 := by
  change D (fun i : Fin (3+1) => Nat.choose 3 i) = _
  rw [D_run (Nat.choose 3)]
  have b₄ : bits 4 = 2 := bits_pow 2
  have b₅ : bits 5 = 3 := bits_succ 2
  simp [run,step,b₄,b₅,Nat.choose_succ_succ,Nat.choose_zero_right,Nat.choose_self]

theorem small_suffix (h : m ≤ 2) : pre P m = dim P - m := by
  have b := pre_upper P m
  rw [small_full h] at b
  by_cases l : m ≤ dim P
  · have := pre_lower l
    omega
  have := pre_zero.mpr ((rho_le_dim P).trans (le_of_not_ge l))
  omega

theorem suffix_mono (l : m ≤ N) (u : N ≤ rho P) :
    N + pre P N ≤ m + pre P m := by
  induction N,l using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have a := pre_step (show n < rho P by omega)
    have b := ih (by omega)
    omega

def Unconditional (N m d : ℕ) := ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
    Fintype.card P = N ∧ pre P m = 0 ∧ dim P = d

theorem zero_suffix_range (p : 0 < N) :
    Unconditional N m d ↔ N ≤ 2^m ∧ bits N ≤ d ∧
      d ≤ (if m+1 ≤ N then G N m else N-1) := by
  constructor
  · rintro ⟨P,i,o,rfl,z,rfl⟩
    have f := rho_iff.mp (pre_zero.mp z)
    exact ⟨volume f,bits_le.mpr (volume (feasible_dim P)),
      by split; exact dim_le_G f (by assumption); exact dim_lt_size P⟩
  rintro ⟨v,l,u⟩
  have s : d ≤ N-1 := by
    split at u
    · rename_i b
      obtain ⟨a,⟨t,_,z⟩,e⟩ := G_spec b v
      have le := dim_lt_size (K a)
      rw [dim_K t,card_K,z,e] at le
      exact u.trans le
    exact u
  by_cases b : d ≤ m
  · obtain ⟨P,i,o,n,r,d'⟩ := atHeight_realized (realize (show d+1 ≤ N by omega)
      (bits_le.mp l) le_rfl (lower_G (by omega) (bits_le.mp l)))
    exact ⟨P,i,o,n,pre_zero.mpr (r.le.trans b),d'⟩
  have a : m+1 ≤ N := by omega
  rw [if_pos a] at u
  obtain ⟨P,i,o,n,r,d'⟩ := atHeight_realized (realize a v (le_of_not_ge b) u)
  exact ⟨P,i,o,n,pre_zero.mpr r.le,d'⟩

#print axioms forced_cube
#print axioms small_suffix
#print axioms zero_suffix_range
end
end OrdRanks
