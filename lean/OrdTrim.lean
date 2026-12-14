import OrdSpan

/-!
# Endpoint deletion on an arbitrary positive sequence of layers
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {h n : ℕ} {a : Fin h → ℕ}

def layer (a : Fin h → ℕ) (i : Fin h) := univ.filter (fun x : K a => x.level = i)
@[simp] theorem layer_mem {i : Fin h} {x : K a} : x ∈ layer a i ↔ x.level = i := by
  simp [layer]

theorem layer_card (a : Fin h → ℕ) (i : Fin h) : (layer a i).card = a i := by
  conv_rhs => rw [← card_fin (a i)]
  symm
  apply card_bij (fun j _ => (⟨i,j⟩ : K a))
  · exact fun _ _ => layer_mem.mpr rfl
  · intro j hj k hk e
    simpa using e
  rintro ⟨k,x⟩ he
  have eq : k = i := layer_mem.mp he
  subst k
  exact ⟨x,mem_univ _,rfl⟩

theorem layer_equal {i : Fin h} (x : K a) (hx : x ∈ layer a i)
    (y : K a) (hy : y ∈ layer a i) (xy : x ≤ y) : x = y := by
  rcases xy.eq_or_lt with e|l
  · exact e
  exact ((K_lt.mp l).ne ((layer_mem.mp hx).trans (layer_mem.mp hy).symm)).elim

theorem layer_ends {a : Fin (n+2) → ℕ} (p : ∀ i, 0 < a i) :
    Ends (layer a 0) (layer a (Fin.last (n+1))) := by
  refine ⟨card_pos.mp (by rw [layer_card]; exact p _),
    card_pos.mp (by rw [layer_card]; exact p _),?_,?_,?_,layer_equal,layer_equal⟩
  · apply disjoint_left.mpr
    intro x hx hy
    have e := (layer_mem.mp hx).symm.trans (layer_mem.mp hy)
    have := congrArg Fin.val e
    simp at this
  · intro x hx y hy
    apply le_of_lt
    rw [K_lt,layer_mem.mp hx]
    exact lt_of_le_of_ne (Fin.zero_le _) (fun e => hy (layer_mem.mpr e.symm))
  intro y hy x hx
  apply le_of_lt
  rw [K_lt,layer_mem.mp hy]
  exact lt_of_le_of_ne (Fin.le_last _) (fun e => hx (layer_mem.mpr e))

theorem slice_dim {L U : Finset (K a)} (φ : Fin n → Fin h) (inc : StrictMono φ)
    (sub : ∀ x : K a, (¬del L x ∧ ¬del U x) ↔ ∃ i, φ i = x.level) :
    dim (Core L U) = dim (K (fun i => a (φ i))) := by
  let f : K (fun i => a (φ i)) → Core L U := fun x =>
    ⟨⟨φ x.level,x.key⟩,(sub _).mpr ⟨x.level,rfl⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨i,k⟩ ⟨j,l⟩ e
    have eq : φ i = φ j := congrArg (fun z : Core L U => z.val.level) e
    have same := inc.injective eq
    subst j
    have t := congrArg Subtype.val e
    have : k = l := by simpa [f] using t
    rw [this]
  have surj : Function.Surjective f := by
    rintro ⟨⟨i,k⟩,hx⟩
    obtain ⟨j,e⟩ := (sub _).mp hx
    change φ j = i at e
    subst i
    exact ⟨⟨j,k⟩,rfl⟩
  let E := Equiv.ofBijective f ⟨inj,surj⟩
  have mono (x y : K (fun i => a (φ i))) : E x ≤ E y ↔ x ≤ y := by
    constructor
    · intro le
      rcases le.eq_or_lt with e|l
      · exact (E.injective e).le
      have h : (f x).val < (f y).val := l
      exact (K_lt.mpr (inc.lt_iff_lt.mp (K_lt.mp h))).le
    intro le
    rcases le.eq_or_lt with rfl|l
    · exact le_rfl
    exact (K_lt.mpr (inc (K_lt.mp l)) : (f x).val < (f y).val).le
  apply le_antisymm
  · apply into_dim
    refine ⟨E.symm,E.symm.injective,?_⟩
    intro x y l
    exact (mono _ _).mp (by simpa using l)
  exact into_dim ⟨E,E.injective,fun _ _ l => (mono _ _).mpr l⟩

def dropLayer (x : ℕ) := if 1 < x then 1 else 0
theorem drop_le (x : ℕ) : dropLayer x ≤ 1 := by unfold dropLayer; split <;> omega

variable (a : Fin (n+2) → ℕ)

def trimSize := n+2 - dropLayer (a 0) - dropLayer (a (Fin.last (n+1)))
def trimIndex (j : Fin (trimSize a)) : Fin (n+2) :=
  ⟨j.val + dropLayer (a 0),by
    have l := j.isLt
    unfold trimSize at l
    omega⟩
def trim (j : Fin (trimSize a)) := a (trimIndex a j)

theorem trim_range (x : K a) :
    (¬del (layer a 0) x ∧ ¬del (layer a (Fin.last (n+1))) x) ↔
      ∃ i, trimIndex a i = x.level := by
  simp only [del,layer_card,layer_mem,Fin.ext_iff,Fin.val_zero,Fin.val_last]
  have u := drop_le (a 0)
  have v := drop_le (a (Fin.last (n+1)))
  constructor
  · intro l
    have b : dropLayer (a 0) ≤ x.level.val := by unfold dropLayer; split <;> omega
    have c : x.level.val + dropLayer (a (Fin.last (n+1))) < n+2 := by
      unfold dropLayer; split <;> omega
    exact ⟨⟨x.level.val-dropLayer (a 0),by unfold trimSize; omega⟩,
      Nat.sub_add_cancel b⟩
  rintro ⟨i,e⟩
  have l := i.isLt
  unfold trimSize at l
  simp only [trimIndex] at e
  constructor
  · rintro ⟨p,z⟩
    rw [dropLayer,if_pos p] at e
    omega
  rintro ⟨p,z⟩
  have r : dropLayer (a (Fin.last (n+1))) = 1 := if_pos p
  omega

theorem span_K (p : ∀ i, 0 < a i) :
    span (K a) = D (trim a) + dropLayer (a 0) + dropLayer (a (Fin.last (n+1))) := by
  have mono : StrictMono (trimIndex a) := by
    intro i j h
    simp only [trimIndex,Fin.lt_def]
    omega
  rw [(layer_ends p).formula,slice_dim (trimIndex a) mono (trim_range a),
    dim_K (fun _ => p _),fee,fee,layer_card,layer_card]
  rfl

theorem span_antichain (a : Fin 1 → ℕ) : span (K a) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply span_le
  let e := Fintype.equivFin (K a)
  refine ⟨Fintype.card (K a),1,fun x => {e x},⟨?_,?_⟩,fun x => by simp⟩
  · intro x y t
    exact e.injective (by simpa using t)
  intro x y t
  rcases t.eq_or_lt with rfl|lt
  · exact Subset.rfl
  exact ((K_lt.mp lt).ne ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)).elim

#print axioms span_K
#print axioms span_antichain
end
end OrdRanks
