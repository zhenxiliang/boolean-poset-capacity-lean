import LongRemainder
import SharpChains
import SharpMiddle

/-!
# Splitting the suffix cube into independently aligned rectangles
GPT、甄喜亮、胡涵

Each product of symmetric chains meets the global middle layer in
exactly as many places as the number of rows in its short dimension.
-/
namespace LongChains
open Finset BooleanExtensions SymmetricChains
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {A B a b k : ℕ}

def turn (A B : ℕ) (z : ℕ × ℕ) := if B ≤ A then z else z.swap

theorem turn_valid {z : ℕ × ℕ} (l : z.1 < max A B) (u : z.2 < min A B) :
    (turn A B z).1 < A ∧ (turn A B z).2 < B := by
  unfold turn
  split <;> (try dsimp) <;> omega

theorem turn_mono (A B : ℕ) {z w : ℕ × ℕ} (l : z.1 ≤ w.1) (u : z.2 ≤ w.2) :
    (turn A B z).1 ≤ (turn A B w).1 ∧ (turn A B z).2 ≤ (turn A B w).2 := by
  unfold turn
  split <;> simp [l,u]

theorem turn_inj (A B : ℕ) : Function.Injective (turn A B) := by
  unfold turn
  intro z w
  split <;> simp

def join (X : Cube a) (Y : Cube b) : Cube (a+b) :=
  (X.disjSum Y).map finSumFinEquiv.toEmbedding

theorem join_eq {X X' : Cube a} {Y Y' : Cube b} :
    join X Y = join X' Y' ↔ X = X' ∧ Y = Y' := by
  simp only [join,map_injective _ |>.eq_iff,disjSum_inj]

theorem unjoin (U : Cube (a+b)) : ∃ X : Cube a, ∃ Y : Cube b, join X Y = U := by
  let e : Cube a × Cube b → Cube (a+b) := fun z => join z.1 z.2
  have bij : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ h => Prod.ext (join_eq.mp h).1 (join_eq.mp h).2,by simp [Cube,pow_add]⟩
  obtain ⟨⟨X,Y⟩,rfl⟩ := bij.2 U
  exact ⟨X,Y,rfl⟩

theorem join_card (X : Cube a) (Y : Cube b) : (join X Y).card = X.card + Y.card := by
  simp [join]

theorem join_mono {X X' : Cube a} {Y Y' : Cube b} (l : X ⊆ X') (u : Y ⊆ Y') :
    join X Y ⊆ join X' Y' := map_subset_map.mpr (disjSum_mono l u)

abbrev Chains (a : ℕ) := Partition (univ : Cube a)

theorem chain_sum (D : Chains a) : ∑ i, D.len i = 2^a := by
  have s := sum_lengths D.len D.z (univ : Finset (Cube a)) (fun _ _ _ => mem_univ _) D.unique
    (fun X _ => D.cover _ (subset_univ X))
  simpa [Cube] using s

variable (D : Chains a) (F : Chains b)

abbrev thin (p : D.I × F.I) := min (D.len p.1) (F.len p.2)
abbrev wide (p : D.I × F.I) := max (D.len p.1) (F.len p.2)
abbrev Lines := Σ p : D.I × F.I, Fin (thin D F p)

def cell (p : D.I × F.I) (z : ℕ × ℕ) : Cube (a+b) :=
  join (D.z p.1 z.1) (F.z p.2 z.2)

theorem cell_unique {p q : D.I × F.I} {z w : ℕ × ℕ}
    (hz : z.1 < D.len p.1 ∧ z.2 < F.len p.2) (hw : w.1 < D.len q.1 ∧ w.2 < F.len q.2)
    (e : cell D F p z = cell D F q w) : p = q ∧ z = w := by
  obtain ⟨l,r⟩ := join_eq.mp e
  obtain ⟨i,x⟩ := D.unique _ _ _ _ hz.1 hw.1 l
  obtain ⟨j,y⟩ := F.unique _ _ _ _ hz.2 hw.2 r
  exact ⟨Prod.ext i j,Prod.ext x y⟩

def diagonal (p : D.I × F.I) (j : ℕ) : ℕ × ℕ :=
  turn (D.len p.1) (F.len p.2) ((a+b)/2-D.lo p.1-F.lo p.2-j,j)

theorem diagonal_ok (p : D.I × F.I) (j : Fin (thin D F p)) :
    (diagonal D F p j).1 < D.len p.1 ∧ (diagonal D F p j).2 < F.len p.2 ∧
    D.lo p.1+(diagonal D F p j).1 + (F.lo p.2+(diagonal D F p j).2) = (a+b)/2 := by
  have l := D.symm p.1
  have r := F.symm p.2
  simp only [card_univ,Fintype.card_fin] at l r
  have m := j.isLt
  unfold thin at m
  unfold diagonal turn
  split <;> dsimp <;> omega

theorem width_count : ∑ p, thin D F p = width (a+b) := by
  have count : (univ : Finset (Lines D F)).card = ∑ p, thin D F p := by
    simp [Lines,Fintype.card_sigma]
  rw [←count]
  have rank_size : width (a+b) =
      ((univ : Cube (a+b)).powersetCard ((a+b)/2)).card := by simp [width]
  rw [rank_size]
  apply card_bij (fun x _ => cell D F x.1 (diagonal D F x.1 x.2))
  · rintro ⟨p,j⟩ _
    obtain ⟨l,u,e⟩ := diagonal_ok D F p j
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    simpa only [cell,join_card,D.rank _ _ l,F.rank _ _ u] using e
  · rintro ⟨p,j⟩ _ ⟨q,i⟩ _ e
    obtain ⟨l,u,_⟩ := diagonal_ok D F p j
    obtain ⟨l',u',_⟩ := diagonal_ok D F q i
    obtain ⟨rfl,t⟩ := cell_unique D F ⟨l,u⟩ ⟨l',u'⟩ e
    have eq := turn_inj _ _ t
    exact congrArg (Sigma.mk p) (Fin.ext (congrArg Prod.snd eq))
  · intro U hU
    obtain ⟨X,Y,rfl⟩ := unjoin U
    obtain ⟨i,x,hx,rfl⟩ := D.cover X (subset_univ _)
    obtain ⟨j,y,hy,rfl⟩ := F.cover Y (subset_univ _)
    have ht := (mem_powersetCard.mp hU).2
    rw [join_card,D.rank _ _ hx,F.rank _ _ hy] at ht
    let z := if F.len j ≤ D.len i then y else x
    have hz : z < thin D F (i,j) := by unfold z thin; dsimp; split <;> omega
    refine ⟨⟨(i,j),⟨z,hz⟩⟩,mem_univ _,?_⟩
    have eq : diagonal D F (i,j) z = (x,y) := by
      unfold diagonal turn z
      dsimp
      split <;> simp <;> omega
    change cell D F (i,j) (diagonal D F (i,j) z) = _
    rw [eq]
    rfl

theorem area_count : ∑ p, wide D F p * thin D F p = 2^(a+b) := by
  have one (p : D.I × F.I) : wide D F p * thin D F p = D.len p.1 * F.len p.2 := by
    unfold wide thin
    rcases le_total (D.len p.1) (F.len p.2) with l|l
    · rw [max_eq_right l,min_eq_left l,mul_comm]
    · rw [max_eq_left l,min_eq_right l]
  simp only [one,Fintype.sum_prod_type]
  rw [←sum_mul_sum,chain_sum,chain_sum,pow_add]

#print axioms width_count
#print axioms area_count
end
end LongChains
