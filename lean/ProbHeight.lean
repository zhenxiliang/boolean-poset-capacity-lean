import ProbHeightLoad

/-! Appendix A.1. A sufficient condition depending on component height. -/
namespace HeightRounding
open Finset BooleanExtensions Blocks
open Route (edge)
open scoped Classical
noncomputable section

def radius (m h : ℕ) := Nat.clog 2 (100*h*m^3)
def gap (t H : ℕ) := 2*t*(H-1)

variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I]
    {A : Set P} (idx : A → I) {g : P → Cube r}
    {w : I → (P → Cube r) → ℝ} {L : ℝ} {m h H t : ℕ}

theorem packing (hd : Decomposition idx h) (hf : Feasible idx g w L)
    (height : ¬OrdRanks.HasChain A (H+1)) (hm : 8 ≤ m) (hh : 1 ≤ h)
    (ht : t ≤ edge m) (hb : 100*h*m^3 ≤ 2^t)
    (space : gap t H + 2*edge m ≤ m)
    (cap : L ≤ (1-3/(m:ℝ))*volume m (gap t H)) :
    Admits P (r+m) := by
  obtain ⟨j,mono⟩ := OrdRanks.height_rank height
  let q := fun x => 2*t * (j x).val
  have qh (x) : q x ≤ gap t H := Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (j x).isLt)
  obtain ⟨f,l,valid,rng,eq,load⟩ := assign idx hd hf space q qh
  let v := fun x : A => f (idx x) x.val
  have b (u : Cube r) (k : ℕ) (hk : k ≤ m) :
      ((requests v l u k).card:ℝ) ≤ (1-2/(m:ℝ))*m.choose k := by
    by_cases ex : ∃ x, l x = k
    · obtain ⟨x,rfl⟩ := ex
      exact (load u _ hk).trans (margin hm space ht hb (rng x).1 (rng x).2 cap)
    · have nil : requests v l u k = ∅ :=
        eq_empty_of_forall_not_mem (fun x h => ex ⟨x,(mem_filter.mp h).2.2⟩)
      rw [nil,card_empty,Nat.cast_zero]
      have m2 : (2:ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
      exact mul_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr m2)) (by positivity)
  have lo (x) := ht.trans (rng x).1
  have hi (x) : l x+t ≤ m := (Nat.add_le_add_left ht _).trans (rng x).2
  obtain ⟨ρ,hρ⟩ := permutations idx v l hm hh hb (by omega) hd.small lo hi b
  let M := fun x z => demand (v x) (l x) t z (ρ (idx x))
  obtain ⟨F,inj,pos⟩ := TestRounding.positiveInjection M zero_lt_one
    (fun _ _ => (demand_range _ _ _ _ _).1) (fun x => demand_total _ (lo x) (hi x) _) hρ
  have pref (x : A) : v x = (F x).1 := (demand_pos (pos x)).1
  have sh (x : A) : 0 < share (l x) t (ρ (idx x)) (F x).2 := (demand_pos (pos x)).2
  refine glue idx hd hf.key f valid (fun x => (F x).2) ?_ ?_ ?_
  · intro x
    have z := rng x
    unfold edge at z
    have a := share_card (sh x)
    constructor
    · intro e; dsimp only at e; rw [e,card_empty] at a; omega
    · intro e; dsimp only at e; rw [e,card_univ,Fintype.card_fin] at a; omega
  · intro x y le
    rcases le.eq_or_lt with e|lt
    · rw [e]
    have e := hd.component x y le
    have sh' := sh x
    rw [e] at sh'
    apply share_order sh' (sh y)
    have a := eq x y e
    have b := Nat.mul_le_mul_left (2*t) (show (j x).val+1 ≤ (j y).val from mono lt)
    rw [Nat.mul_add,Nat.mul_one] at b
    unfold q at a
    omega
  · intro x y p z
    exact inj (Prod.ext ((pref x).symm.trans (p.trans (pref y))) z)

/-- Formula (A1), including arbitrarily many elements at one height. For a
decomposition, any nonempty exterior chain lies in a single component. -/
theorem appendix_one (hd : Decomposition idx h) (hf : Feasible idx g w L)
    (height : ¬OrdRanks.HasChain A (H+1)) (hm : 8 ≤ m) (hh : 1 ≤ h)
    (ht : radius m h ≤ edge m)
    (space : gap (radius m h) H + 2*edge m ≤ m)
    (cap : L ≤ (1-3/(m:ℝ))*volume m (gap (radius m h) H)) :
    dim P ≤ r+m := by
  exact dim_le (packing idx hd hf height hm hh ht (Nat.le_pow_clog (by decide) _) space cap)

#print axioms appendix_one

end
end HeightRounding
