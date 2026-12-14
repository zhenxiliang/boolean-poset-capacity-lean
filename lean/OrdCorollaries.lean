import OrdSharpRank
import OrdSpan

/-!
# Boundary cases, sharp total error and rank spans of the witnesses
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {m N r d h : ℕ}

theorem height_one (c : Height P 1) :
    rho P = bits (Fintype.card P) ∧ dim P = bits (Fintype.card P) := by
  have v := bits_le.mpr (volume (rho_spec P))
  have l := rho_le_dim P
  let k := bits (Fintype.card P)
  have b : Fintype.card P ≤ Fintype.card (Cube k) := by
    rw [Fintype.card_finset,Fintype.card_fin]
    exact bits_le.mp le_rfl
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le b
  obtain ⟨t,ht⟩ := height_rank c.2
  have z : dim P ≤ bits (Fintype.card P) := by
    refine dim_le ⟨f,f.injective,?_⟩
    intro x y le
    rcases le.eq_or_lt with rfl|lt
    · exact Subset.rfl
    have := ht lt
    omega
  omega

theorem chain_span (c : HasChain P (h+1)) : h ≤ span P := by
  obtain ⟨f,hf⟩ := c
  obtain ⟨n,k,g,hg,b⟩ := span_spec P
  let t : Fin (h+1) → Fin (span P+1) :=
    fun i => ⟨(g (f i)).card-k,by have := b (f i); omega⟩
  have tmono : StrictMono t := by
    intro i j l
    have x := b (f i)
    have y := b (f j)
    have z := weak_card hg (hf l)
    change (g (f i)).card < (g (f j)).card at z
    simp only [t,Fin.lt_def]
    omega
  have u := Fintype.card_le_of_injective _ tmono.injective
  simp only [Fintype.card_fin] at u
  omega

theorem K_top {a : Fin (m+1) → ℕ} (p : ∀ i, 0 < a i) (b : ∀ i, a i ≤ bin m i) :
    ∃ z : K a, ∀ x, x ≤ z := by
  refine ⟨⟨Fin.last m,⟨0,p _⟩⟩,?_⟩
  rintro ⟨i,k⟩
  by_cases e : i = Fin.last m
  · subst i
    have l := b (Fin.last m)
    simp [bin] at l
    have eq : k = ⟨0,p _⟩ := Fin.ext (by simp only; omega)
    rw [eq]
  exact Or.inr (show i < Fin.last m from lt_of_le_of_ne (Fin.le_last _) e)

theorem head_span (r : ℕ) {x y : P} (l : ∀ z, x ≤ z) (u : ∀ z, z ≤ y) :
    span (Head r P) = dim (Head r P) := by
  have hi (z : Head r P) : z ≤ toLex (.inr y) := by
    obtain ⟨i|z,rfl⟩ := toLex.surjective z
    · exact Sum.Lex.sep _ _
    exact Sum.Lex.inr (u z)
  cases r with
  | zero =>
    exact span_bounded (x := toLex (.inr x)) (by
      intro z
      obtain ⟨i|z,rfl⟩ := toLex.surjective z
      · exact i.elim0
      exact Sum.Lex.inr (l z)) hi
  | succ r =>
    exact span_bounded (x := toLex (.inl 0)) (by
      intro z
      obtain ⟨i|z,rfl⟩ := toLex.surjective z
      · exact Sum.Lex.inl (Fin.zero_le _)
      exact Sum.Lex.sep _ _) hi

def JointSpan (N r m d : ℕ) := ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
    Fintype.card P = N ∧ pre P m = r ∧ rho P = r+m ∧ Height P (r+m+1) ∧
      dim P = d ∧ span P = d

theorem joint_span_witness (s : r+m+1 ≤ N) (v : N ≤ 2^(r+m)) (l : r+m ≤ d)
    (u : d ≤ r + G (limitN N r m) m) : JointSpan N r m d := by
  have binvol : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have b : m+1 ≤ limitN N r m := by unfold limitN; omega
  obtain ⟨a,p,c,t,e⟩ := profile_for_value b (min_le_right _ _)
    (show m ≤ d-r by omega) (by omega)
  obtain ⟨w,hw⟩ := K_bottom p c
  obtain ⟨z,hz⟩ := K_top p c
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
  have vol : Fintype.card X + k ≤ 2^dim X := by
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
  exact ⟨Pad X k,inferInstance,inferInstance,Pad.card_pad.trans eq,pre_eq,hr,ht,
    (Pad.preserve_dim vol).trans dx,(pad_span k (head_span r hw hz) vol).trans dx⟩

theorem rank_span_spectrum (s : m+1 ≤ N) (v : N ≤ 2^m) :
    (∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
      Fintype.card P = N ∧ rho P = m ∧ Height P (m+1) ∧ span P = d) ↔
      m ≤ d ∧ d ≤ G N m := by
  constructor
  · rintro ⟨P,i,o,rfl,rfl,ht,rfl⟩
    exact ⟨chain_span ht.1,(span_dim P).trans (dim_le_G (rho_spec P) s)⟩
  rintro ⟨l,u⟩
  have x : 0+m+1 ≤ N := by omega
  have y : N ≤ 2^(0+m) := by simpa
  have z : limitN N 0 m = N := by simp [limitN,min_eq_left v]
  obtain ⟨P,i,o,c,_,r,h,_,b⟩ := joint_span_witness x y (show 0+m ≤ d by omega)
    (by rw [z]; simpa)
  exact ⟨P,i,o,c,by simpa using r,by simpa using h,b⟩

theorem full_maximum (m : ℕ) :
    IsGreatest {d | ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P), rho P = m ∧ dim P = d}
      (D (bin m)) := by
  have f : Feasible (T m) m := K_feasible (fun _ => le_rfl)
  refine ⟨⟨T m,inferInstance,inferInstance,
    (height_of_chain (K_chain (bin_pos m)) f).2,dim_K (bin_pos _)⟩,?_⟩
  rintro _ ⟨P,i,o,rfl,rfl⟩
  exact (into_dim (feasible_iff.mp (rho_spec P))).trans_eq (dim_K (bin_pos _))

#print axioms height_one
#print axioms full_maximum
#print axioms rank_span_spectrum
#print axioms joint_span_witness
end
end OrdRanks
