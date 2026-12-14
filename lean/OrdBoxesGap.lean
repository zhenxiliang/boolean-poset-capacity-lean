import OrdBoxesRate

/-!
# Simultaneous linear gap for all the separate height-two tests
-/
namespace OrdRanks.BoxesGap
open BooleanExtensions Boxes Real Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

structure Pass (M b n : ℕ) : Prop where
  size : Fintype.card (Q M b) ≤ 2^n
  prefixLP : ∀ (A : Set (Q M b)) (I : Type) (_ : Fintype I) (idx : A → I),
    16*(skeleton A).card ≤ M → Blocks.Lambda idx = (Fintype.card (Q M b) : ℝ)
  one : dim (Q 1 b) ≤ n
  component : ∀ A : Set (Q M b), Connected A → dim A ≤ n
  ranks : ∃ t : Q M b → Fin (n+1), FitsRanks t (bin n) ∧ BothCones t

theorem pass {M b k : ℕ} (pm : 1 ≤ M) (pb : 1 ≤ b) (p : 0 < k)
    (v : 2*(2*k+1)*(2*b*M) ≤ 2^(2*k)) (c : 4*b ≤ 2^k) : Pass M b (2*k) := by
  have one : dim (Q 1 b) ≤ 2*k := by
    have e : b ≤ 2^(k-1) := by
      have : 2^k = 2^(k-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel p]
      omega
    have l : Boxes.D b ≤ k-1 := bits_le.mpr e
    rw [single_dim pb]
    split <;> omega
  refine ⟨?_,?_,one,fun _ h => (component_bound h).trans one,⟨_,rank_cones p v c⟩⟩
  · rw [card_Q]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*(2*k+1))).trans v
  intro A I f idx s
  rw [every_skeleton idx pm pb s,card_Q]
  push_cast
  rfl

theorem tall {M b n : ℕ} (pb : 1 ≤ b) (h : maxCopies n b < M) : n < dim (Q M b) := by
  by_contra! l
  obtain ⟨f,hf⟩ := dim_spec (P := Q M b)
  have u : Into (Q M b) (Cube (dim (Q M b))) := ⟨f,hf⟩
  obtain ⟨g,i,m⟩ := u.trans (cube_extend l)
  exact not_le_of_gt h (le_csSup (bounded pb n) (show M ∈ possible n b from ⟨g,i,m⟩))

theorem exact_height {M b : ℕ} (pm : 1 ≤ M) (pb : 1 ≤ b) : Height (Q M b) 2 := by
  let g : Fin 2 → Q M b := fun i => ⟨⟨0,pm⟩,decide (i.val=1),⟨0,pb⟩⟩
  have hg : StrictMono g := by
    intro x y h
    have u : (g x).pt.1 = false := decide_eq_false (by omega : x.val ≠ 1)
    have v : (g y).pt.1 = true := decide_eq_true (by omega : y.val = 1)
    exact lt_of_le_of_ne ⟨rfl,.inr ⟨u,v⟩⟩ (fun e => by rw [e,v] at u; contradiction)
  have t : StrictMono (fun x : Q M b => level x.pt.1) := by
    intro x y l
    obtain ⟨u,v⟩ := l.le.2.resolve_left l.ne
    dsimp only
    rw [u,v]
    decide
  exact ⟨⟨g,hg⟩,fun c => by have := chain_le t c; omega⟩

/-- The shorter test dimension is 2 floor(c*l), where α+τ<c<1.
Thus even the rank and both cone checks pass linearly below the true
dimension in the same examples. -/
theorem gap_at {α β τ c : ℝ} {b : ℕ → ℕ} (pb : ∀ l, 1 ≤ b l)
    (lim : Tendsto (fun l => rate2 (2*l) (b l)) atTop (𝓝 α))
    (p : 0 < α) (bl : 0 < β) (bu : β < 1/4) (root : entropy (2*β) = 2*α)
    (t : α < τ) (g : entropy (1/2-β)-α < τ) (l : α+τ < c) (u : c < 1) :
    ∀ᶠ i in atTop, Height (Q (mult τ i) (b i)) 2 ∧
      2*i < dim (Q (mult τ i) (b i)) ∧ Pass (mult τ i) (b i) (2*short c i) ∧
      (1-c)*(2*i) ≤ (dim (Q (mult τ i) (b i)):ℝ) - 2*short c i := by
  have tp := p.trans t
  have J := (copy_limit pb lim bl bu root).1
  filter_upwards [short_room pb lim p t l u,J.eventually_lt (mult_rate tp) g] with i h m
  have pm := positive tp i
  have big : maxCopies (2*i) (b i) < mult τ i := by
    by_cases z : maxCopies (2*i) (b i) = 0
    · omega
    exact rate2_large (Nat.pos_of_ne_zero z) m
  have d := tall (pb i) big
  refine ⟨exact_height pm (pb i),d,pass pm (pb i) h.1 h.2.2.1 h.2.2.2,?_⟩
  have cp : 0 < c := by linarith
  have le : (short c i:ℝ) ≤ c*i := Nat.floor_le (by positivity)
  have e : (2:ℝ)*i < dim (Q (mult τ i) (b i)) := by exact_mod_cast d
  linarith

theorem linear_gap {α : ℝ} {b : ℕ → ℕ} (pb : ∀ l, 1 ≤ b l)
    (lim : Tendsto (fun l => rate2 (2*l) (b l)) atTop (𝓝 α))
    (p : 0 < α) (u : α < 1/2) :
    ∃ τ c : ℝ, α < τ ∧ α+τ < c ∧ c < 1 ∧
      Tendsto (fun i => rate2 (2*i) (Fintype.card (Q (mult τ i) (b i)))) atTop (𝓝 (α+τ)) ∧
      ∀ᶠ i in atTop, Height (Q (mult τ i) (b i)) 2 ∧
       2*i < dim (Q (mult τ i) (b i)) ∧ Pass (mult τ i) (b i) (2*short c i) ∧
       (1-c)*(2*i) ≤ (dim (Q (mult τ i) (b i)):ℝ) - 2*short c i := by
  obtain ⟨β,⟨⟨bl,bu⟩,root⟩,_⟩ := choose_beta p u
  have g := (copy_limit pb lim bl bu root).2
  obtain ⟨τ,l,h⟩ := exists_between (max_lt (by linarith : α < 1-α) g)
  obtain ⟨c,v,w⟩ := exists_between (by linarith : α+τ < 1)
  obtain ⟨t,r⟩ := max_lt_iff.mp l
  exact ⟨τ,c,t,v,w,by simp only [card_Q]; exact size_rate pb lim (p.trans t),
    gap_at pb lim p bl bu root t r v w⟩

#print axioms linear_gap
end
end OrdRanks.BoxesGap
