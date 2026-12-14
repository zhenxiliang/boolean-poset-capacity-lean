import OrdPath
open Finset BooleanExtensions OrdRanks
open scoped Classical
noncomputable section
namespace Boxes
set_option maxHeartbeats 1000000
variable {I : Type} {r d : ℕ}

def tile (X : Cube r) (d : ℕ) :=
  window (X \ first r d) (X ∪ first r d)

theorem tile_spec (X Y : Cube r) (d : ℕ) :
    Y ∈ tile X d ↔ ∀ j : Fin r, d ≤ j.val → (j ∈ Y ↔ j ∈ X) := by
  simp only [tile,window,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨lo,hi⟩ j h
    have a : j ∉ first r d := by simp [first,not_lt_of_ge h]
    exact ⟨fun hy => (mem_union.mp (hi hy)).resolve_right a,
      fun hx => lo (mem_sdiff.mpr ⟨hx,a⟩)⟩
  · intro e
    constructor
    · intro j hj
      have a := mem_sdiff.mp hj
      exact (e j (le_of_not_gt (fun h => a.2 (by simp [first,h])))).mpr a.1
    · intro j hj
      rcases lt_or_ge j.val d with h|h
      · exact mem_union.mpr (.inr (by simp [first,h]))
      exact mem_union.mpr (.inl ((e j h).mp hj))

theorem tile_size (X : Cube r) (e : d ≤ r) : (tile X d).card = 2^d := by
  let F := first r d
  have key : (X \ F) ∪ F = X ∪ F := by
    ext j
    simp only [mem_union,mem_sdiff]
    tauto
  have sum : (X ∪ F).card = (X \ F).card + d := by
    rw [← key,card_union_of_disjoint sdiff_disjoint,show F.card = d from card_first e]
  unfold tile
  rw [card_window (sdiff_subset.trans subset_union_left),sum,Nat.add_sub_cancel_left]

def inset (X : Cube r) (e : d ≤ r) (Y : Cube d) : Cube r :=
  (X \ first r d) ∪ Y.map (Fin.castLEEmb e)

theorem inset_in (X : Cube r) (e : d ≤ r) (Y : Cube d) : inset X e Y ∈ tile X d := by
  rw [tile_spec]
  intro j h
  have a : j ∉ first r d := by simp [first,not_lt_of_ge h]
  have b : j ∉ Y.map (Fin.castLEEmb e) := by
    intro z
    obtain ⟨i,_,rfl⟩ := mem_map.mp z
    exact (not_lt_of_ge h) i.isLt
  simp [inset,a,b]

theorem inset_mono (X : Cube r) (e : d ≤ r) : Monotone (inset X e) :=
  fun _ _ le => union_subset_union Subset.rfl (map_subset_map.mpr le)

theorem inset_inj (X : Cube r) (e : d ≤ r) : Function.Injective (inset X e) := by
  have mem (Y : Cube d) (i : Fin d) : Fin.castLEEmb e i ∈ inset X e Y ↔ i ∈ Y := by
    have a : Fin.castLEEmb e i ∈ first r d := mem_filter.mpr ⟨mem_univ _,i.isLt⟩
    simp only [inset,mem_union,mem_sdiff,a,not_true_eq_false,and_false,false_or]
    exact mem_map' _
  intro Y Z eq
  ext i
  rw [← mem Y i,eq,mem]

/-- Dyadic packing: take the smallest required cube last. Any unoccupied
point can then be expanded in its low coordinates without hitting a prior tile. -/
theorem pack (D : I → ℕ) (S : Finset I) (cap : ∑ i ∈ S, 2^D i ≤ 2^r) :
    ∃ a : I → Cube r, ∀ i ∈ S, ∀ j ∈ S, ∀ X ∈ tile (a i) (D i),
      X ∈ tile (a j) (D j) → i = j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨i,hi,least⟩ := exists_min_image S D ne
      have c := sum_erase_add S (fun j => 2^D j) hi
      dsimp only at c
      have p : 0 < 2^D i := by positivity
      have small : ∑ j ∈ S.erase i, 2^D j < 2^r := by omega
      obtain ⟨a,dis⟩ := ih (S.erase i) (erase_ssubset hi) small.le
      let used := (S.erase i).biUnion fun j => tile (a j) (D j)
      have u : used.card < (univ : Finset (Cube r)).card := by
        rw [card_univ,Fintype.card_finset,Fintype.card_fin]
        apply lt_of_le_of_lt _ small
        apply card_biUnion_le.trans
        apply sum_le_sum
        intro j hj
        have b := (single_le_sum (f:=fun j => 2^D j) (fun _ _ => Nat.zero_le _) hj).trans small.le
        have d : D j ≤ r := by
          exact le_of_not_gt (fun l => not_lt_of_ge b (Nat.pow_lt_pow_right (by decide : 1 < 2) l))
        exact (tile_size (a j) d).le
      obtain ⟨z,_,hz⟩ := exists_mem_not_mem_of_card_lt_card u
      have no (j) (hj : j ∈ S) (ne : j ≠ i) (Y) (hy : Y ∈ tile z (D i))
          (hy' : Y ∈ tile (a j) (D j)) : False := by
        apply hz
        refine mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne,hj⟩,(tile_spec _ _ _).mpr ?_⟩
        intro t ht
        exact ((tile_spec _ _ _).mp hy t ((least j hj).trans ht)).symm.trans
          ((tile_spec _ _ _).mp hy' t ht)
      refine ⟨fun j => if j=i then z else a j,?_⟩
      intro j hj l hl Y y v
      by_cases ji : j = i <;> by_cases li : l = i <;> simp only [ji,li,if_true,if_false] at y v
      · exact ji.trans li.symm
      · exact (no l hl li Y y v).elim
      · exact (no j hj ji Y v y).elim
      exact dis j (mem_erase.mpr ⟨ji,hj⟩) l (mem_erase.mpr ⟨li,hl⟩) Y y v
    · exact ⟨fun _ => ∅,fun _ hi => (ne ⟨_,hi⟩).elim⟩
end Boxes
