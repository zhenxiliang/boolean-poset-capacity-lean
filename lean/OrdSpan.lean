import OrdJoint

/-!
# Minimum rank span and the endpoint deletion formula (R2)

The end layers are given as actual subsets of an arbitrary finite poset.
The intervening induced suborder may be empty.
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {P : Type} [PartialOrder P] [Fintype P] {k n w : ℕ}

def Band (P : Type) [PartialOrder P] (w : ℕ) :=
  ∃ (n k : ℕ) (f : P → Cube n), Weak f ∧ ∀ x, k ≤ (f x).card ∧ (f x).card ≤ k+w

theorem band_dim (P : Type) [PartialOrder P] [Fintype P] : Band P (dim P) := by
  obtain ⟨f,hf⟩ := dim_spec (P := P)
  exact ⟨_,0,f,hf,fun x => ⟨Nat.zero_le _,by simpa using card_le_univ (f x)⟩⟩

theorem span_exists (P : Type) [PartialOrder P] [Fintype P] :
    ∃ w, Band P w := ⟨_,band_dim P⟩

def span (P : Type) [PartialOrder P] [Fintype P] := Nat.find (span_exists P)
theorem span_spec (P : Type) [PartialOrder P] [Fintype P] : Band P (span P) :=
  Nat.find_spec (span_exists P)
theorem span_le (b : Band P w) : span P ≤ w := Nat.find_min' (span_exists P) b
theorem span_dim (P : Type) [PartialOrder P] [Fintype P] : span P ≤ dim P := span_le (band_dim P)

structure Ends (L U : Finset P) : Prop where
  lo : L.Nonempty
  hi : U.Nonempty
  dis : Disjoint L U
  low : ∀ x ∈ L, ∀ y ∉ L, x ≤ y
  high : ∀ y ∈ U, ∀ x ∉ U, x ≤ y
  alo : ∀ x ∈ L, ∀ y ∈ L, x ≤ y → x = y
  ahi : ∀ x ∈ U, ∀ y ∈ U, x ≤ y → x = y

def del (L : Finset P) (x : P) := 1 < L.card ∧ x ∈ L
def fee (L : Finset P) := if 1 < L.card then 1 else 0
abbrev Core (L U : Finset P) := {x : P // ¬del L x ∧ ¬del U x}

variable {L U : Finset P}
theorem Ends.bound (e : Ends L U) (b : Band P w) :
    dim (Core L U) + fee L + fee U ≤ w := by
  obtain ⟨n,k,f,hf,h⟩ := b
  let A := L.biUnion f
  let B := (univ : Cube n).filter (fun i => ∀ y ∈ U, i ∈ f y)
  have low (x : P) (hx : x ∈ L) : f x ⊆ A :=
    fun _ hi => mem_biUnion.mpr ⟨x,hx,hi⟩
  have high (y : P) (hy : y ∈ U) : B ⊆ f y := fun _ hi => (mem_filter.mp hi).2 y hy
  have l (x : P) (hx : ¬del L x) : A ⊆ f x := by
    intro i hi
    obtain ⟨z,hz,m⟩ := mem_biUnion.mp hi
    by_cases q : x ∈ L
    · have eq := card_le_one.mp (le_of_not_gt (fun p => hx ⟨p,q⟩)) z hz x q
      exact eq ▸ m
    exact hf.2 (e.low z hz x q) m
  have u (x : P) (hx : ¬del U x) : f x ⊆ B := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro z hz
    by_cases q : x ∈ U
    · have eq := card_le_one.mp (le_of_not_gt (fun p => hx ⟨p,q⟩)) x q z hz
      exact eq ▸ hi
    exact hf.2 (e.high z hz x q) hi
  have ab : A ⊆ B := by
    have all (z : P) (hz : z ∈ U) : A ⊆ f z :=
      l z (fun p => disjoint_left.mp e.dis p.2 hz)
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,fun z hz => all z hz hi⟩
  have al : k + fee L ≤ A.card := by
    unfold fee
    split
    · rename_i hL
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hL
      by_contra! fail
      have a := (h x).1
      have b := (h y).1
      exact ne (hf.1 ((eq_of_subset_of_card_le (low x hx) (by omega)).trans
        (eq_of_subset_of_card_le (low y hy) (by omega)).symm))
    obtain ⟨x,hx⟩ := e.lo
    exact (h x).1.trans (card_le_card (low x hx))
  have bu : B.card + fee U ≤ k+w := by
    unfold fee
    split
    · rename_i hU
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hU
      by_contra! fail
      have a := (h x).2
      have b := (h y).2
      exact ne (hf.1 ((eq_of_subset_of_card_le (high x hx) (by omega)).symm.trans
        (eq_of_subset_of_card_le (high y hy) (by omega))))
    obtain ⟨y,hy⟩ := e.hi
    exact (card_le_card (high y hy)).trans (h y).2
  have bnd := interval_bound (f := fun x : Core L U => f x.val)
    ⟨hf.1.comp Subtype.val_injective,fun _ _ h => hf.2 h⟩
    (fun x => l x.val x.property.1) (fun x => u x.val x.property.2)
  have eq := card_sdiff_add_card_eq_card ab
  omega


def bottomLabel (i : Fin n) (d : ℕ) : Cube (n+d+n) :=
  join (join (univ.erase i,(∅ : Cube d)),∅)
def centerLabel (n : ℕ) (X : Cube k) : Cube (n+k+n) := join (join (univ,X),∅)
def topLabel (i : Fin n) (d : ℕ) : Cube (n+d+n) := join (join (univ,(univ : Cube d)),{i})

theorem bottom_card (i : Fin n) (d : ℕ) : (bottomLabel i d).card = n-1 := by
  simp [bottomLabel,join_card,card_erase_of_mem]
theorem center_card (n : ℕ) (X : Cube k) : (centerLabel n X).card = n+X.card := by
  simp [centerLabel,join_card]
theorem top_card (i : Fin n) (d : ℕ) : (topLabel i d).card = n+d+1 := by
  simp [topLabel,join_card]

theorem bottom_inj (d : ℕ) : Function.Injective (fun i : Fin n => bottomLabel i d) := by
  intro i j h
  have q := congrArg Prod.fst (join_inj h)
  have eq := congrArg Prod.fst (join_inj q)
  exact (erase_inj univ (mem_univ _)).mp eq
theorem center_inj (n : ℕ) : Function.Injective (centerLabel (k := k) n) := by
  intro X Y h
  have q := congrArg Prod.fst (join_inj h)
  have eq := congrArg Prod.snd (join_inj q)
  exact eq
theorem top_inj (d : ℕ) : Function.Injective (fun i : Fin n => topLabel i d) := by
  intro i j h
  have q := congrArg Prod.snd (join_inj h)
  simpa using q

theorem Ends.build (e : Ends L U) :
    Band P (dim (Core L U) + fee L + fee U) := by
  let d := dim (Core L U)
  let n := Fintype.card P
  let idx := Fintype.equivFin P
  obtain ⟨f,hf⟩ := dim_spec (P := Core L U)
  let g : P → Cube (n+d+n) := fun x =>
    if l : del L x then bottomLabel (idx x) d
    else if u : del U x then topLabel (idx x) d
    else centerLabel n (f ⟨x,l,u⟩)
  have card (x : Core L U) : (f x).card ≤ d := by simpa [d] using card_le_univ (f x)
  have np : 0 < n := by
    obtain ⟨x,_⟩ := e.lo
    exact Fintype.card_pos_iff.mpr ⟨x⟩
  refine ⟨n+d+n,n-fee L,g,⟨?_,?_⟩,?_⟩
  · intro x y eq
    have bad (x : Core L U) (i : Fin n) : centerLabel n (f x) ≠ topLabel i d := by
      intro eq
      have t := congrArg Finset.card eq
      rw [center_card,top_card] at t
      have := card x
      omega
    unfold g at eq
    have bt (i j : Fin n) : bottomLabel i d ≠ topLabel j d := by
      intro h
      have t := congrArg Finset.card h
      rw [bottom_card,top_card] at t
      omega
    have bc (i : Fin n) (z : Core L U) : bottomLabel i d ≠ centerLabel n (f z) := by
      intro h
      have t := congrArg Finset.card h
      rw [bottom_card,center_card] at t
      omega
    by_cases lx : del L x
    · rw [dif_pos lx] at eq
      by_cases ly : del L y
      · rw [dif_pos ly] at eq
        exact idx.injective (bottom_inj d eq)
      rw [dif_neg ly] at eq
      split at eq
      · exact (bt _ _ eq).elim
      · exact (bc _ _ eq).elim
    rw [dif_neg lx] at eq
    by_cases ly : del L y
    · rw [dif_pos ly] at eq
      split at eq
      · exact (bt _ _ eq.symm).elim
      · exact (bc _ _ eq.symm).elim
    rw [dif_neg ly] at eq
    split at eq <;> split at eq
    · exact idx.injective (top_inj d eq)
    · exact (bad _ _ eq.symm).elim
    · exact (bad _ _ eq).elim
    exact congrArg Subtype.val (hf.1 (center_inj n eq))
  · intro x y l
    have lo (p : del L y) : x = y := by
      by_cases z : x ∈ L
      · exact e.alo x z y p.2 l
      exact le_antisymm l (e.low y p.2 x z)
    have hi (p : del U x) : x = y := by
      by_cases z : y ∈ U
      · exact e.ahi x p.2 y z l
      exact le_antisymm l (e.high x p.2 y z)
    by_cases eq : x = y
    · rw [eq]
    have nl : ¬ del L y := fun t => eq (lo t)
    have nu : ¬ del U x := fun t => eq (hi t)
    unfold g
    rw [dif_neg nl]
    split
    · split
      · exact join_mono ⟨join_mono ⟨subset_univ _,empty_subset _⟩,empty_subset _⟩
      exact join_mono ⟨join_mono ⟨subset_univ _,empty_subset _⟩,empty_subset _⟩
    split
    · exact join_mono ⟨join_mono ⟨le_rfl,subset_univ _⟩,empty_subset _⟩
    exact join_mono ⟨join_mono ⟨le_rfl,hf.2 l⟩,le_rfl⟩
  · intro x
    change n-fee L ≤ (g x).card ∧ (g x).card ≤ n-fee L+(d+fee L+fee U)
    unfold g
    split
    · rename_i p
      rw [bottom_card,fee,if_pos p.1]
      omega
    split
    · rename_i p
      rw [top_card,show fee U = 1 from if_pos p.1]
      omega
    rename_i l u
    rw [center_card]
    have t := card ⟨x,l,u⟩
    omega


/-- R2, deleting exactly the two nonsingleton end layers, if present. -/
theorem Ends.formula (e : Ends L U) :
    span P = dim (Core L U) + fee L + fee U :=
  le_antisymm (span_le e.build) (e.bound (span_spec P))

theorem span_bounded {x y : P} (l : ∀ z, x ≤ z) (u : ∀ z, z ≤ y) :
    span P = dim P := by
  obtain ⟨n,k,f,hf,h⟩ := span_spec P
  have b := interval_bound hf (fun z => hf.2 (l z)) (fun z => hf.2 (u z))
  have c := card_sdiff_add_card_eq_card (hf.2 (l y))
  have := (h x).1
  have := (h y).2
  exact le_antisymm (span_dim _) (by omega)

theorem span_into {Q : Type} [PartialOrder Q] [Fintype Q] (t : Into P Q) :
    span P ≤ span Q := by
  obtain ⟨f,i,m⟩ := t
  obtain ⟨n,k,g,w,h⟩ := span_spec Q
  exact span_le ⟨n,k,g ∘ f,⟨w.1.comp i,fun _ _ l => w.2 (m l)⟩,fun _ => h _⟩

theorem pad_span (k : ℕ) (eq : span P = dim P)
    (v : Fintype.card P + k ≤ 2^dim P) : span (Pad P k) = dim P := by
  exact le_antisymm ((span_dim _).trans_eq (Pad.preserve_dim v))
    (eq ▸ span_into (P := P) Pad.core)

#print axioms Ends.formula
#print axioms pad_span
end
end OrdRanks
