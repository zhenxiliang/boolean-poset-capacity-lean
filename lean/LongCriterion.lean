import LongCriticalPacking

/-! Necessity of the finite-group cut criterion follows from central
bands of arbitrary radii. A chain contributes at most one point per rank. -/
namespace LongChains.Critical
open Real Filter Finset SymmetricChains BooleanExtensions
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {N d : ℕ} {G : Type}

def Realized (m l : G → ℕ) (N : ℕ) : Prop :=
  ∃ f : (Σ g, Fin (m g) × Fin (l g)) → Cube N, Function.Injective f ∧
    ∀ g i, StrictMono fun j => f ⟨g,i,j⟩

def Attainable (p : G → ℝ) (l : ℕ → G → ℕ) : Prop :=
  ∃ m : ℕ → G → ℕ, (∀ g, Tendsto (fun N => (m N g:ℝ)/width N) atTop (𝓝 (p g))) ∧
    ∀ᶠ N in atTop, Realized (m N) (l N) N

def CutTest (p D : G → ℝ) := ∀ S : Finset G, S.Nonempty →
  ∑ g ∈ S, p g*D g ≤ J (∑ g ∈ S, p g)

theorem tail_card (N d : ℕ) :
    (univ.filter fun X : Cube N => X.card ∉ ranks N d).card = tails N d := by
  have c : (univ.filter fun X : Cube N => X.card ∈ ranks N d).card = middle N d := by
    rw [←sum_card_fiberwise_eq_card_filter _ _ card]
    apply sum_congr rfl
    intro j _
    have q : (univ.filter fun X : Cube N => X.card = j) =
        (univ : Cube N).powersetCard j := by ext X; simp
    rw [q,card_powersetCard,card_univ,Fintype.card_fin]
  have e := filter_card_add_filter_neg_card_eq_card (s:=univ) (fun X : Cube N => X.card ∈ ranks N d)
  rw [c,card_univ,Fintype.card_finset,Fintype.card_fin] at e
  unfold tails
  omega

theorem Realized.restrict {m l : G → ℕ} (h : Realized m l N) (S : Finset G) :
    Realized (fun g : S => m g) (fun g : S => l g) N := by
  obtain ⟨f,inj,mono⟩ := h
  let lift := fun i : Σ g : S, Fin (m g) × Fin (l g) =>
    (⟨i.1.val,i.2⟩ : Σ g, Fin (m g) × Fin (l g))
  have li : Function.Injective lift := by
    rintro ⟨⟨g,hg⟩,x⟩ ⟨⟨i,hi⟩,y⟩ e
    change (⟨g,x⟩ : Σ g, Fin (m g) × Fin (l g)) = ⟨i,y⟩ at e
    cases e
    rfl
  exact ⟨f ∘ lift,inj.comp li,fun g i => mono _ _⟩

theorem Realized.count [Fintype G] {m l : G → ℕ} (h : Realized m l N) (d : ℕ) :
    ∑ g, m g*l g ≤ (∑ g, m g)*d + tails N d := by
  obtain ⟨f,inj,mono⟩ := h
  let U := Σ g, Fin (m g) × Fin (l g)
  let J := univ.filter fun i : U => (f i).card ∈ ranks N d
  let K := univ.filter fun i : U => (f i).card ∉ ranks N d
  let P := Σ g, Fin (m g)
  let tag := fun i : U => ((⟨i.1,i.2.1⟩ : P), (f i).card)
  have inside : J.card ≤ ((univ : Finset P) ×ˢ ranks N d).card := by
    apply card_le_card_of_injOn tag
    · intro i hi
      exact mem_product.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · rintro ⟨g,i,x⟩ _ ⟨g',i',x'⟩ _ e
      obtain ⟨a,b⟩ := Prod.mk.inj e
      change (⟨g,i⟩ : P) = ⟨g',i'⟩ at a
      cases a
      have inc : StrictMono (fun z => (f ⟨g,i,z⟩).card) :=
        fun _ _ h => card_lt_card (mono g i h)
      have z := inc.injective b
      cases z
      rfl
  have outside : K.card ≤ (univ.filter fun X : Cube N => X.card ∉ ranks N d).card := by
    apply card_le_card_of_injOn f _ (inj.injOn)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have vol : J.card + K.card = Fintype.card U :=
    (filter_card_add_filter_neg_card_eq_card _).trans card_univ
  rw [tail_card] at outside
  rw [card_product,ranks_card,card_univ] at inside
  simpa [vol,P,U,Fintype.card_sigma] using (add_le_add inside outside)

theorem Realized.sum_bound {m l : G → ℕ} (h : Realized m l N) (d : ℕ) (S : Finset G) :
    ∑ g ∈ S, (m g:ℝ)/width N * ((l g:ℝ)/√(N:ℝ)) ≤
      (∑ g ∈ S, (m g:ℝ)/width N) * (d/√(N:ℝ)) + tail N d := by
  have b := (h.restrict S).count d
  rw [←sum_subtype S (fun _ => Iff.rfl) (fun g => m g*l g),
    ←sum_subtype S (fun _ => Iff.rfl) m] at b
  have t : ∑ g ∈ S, (m g:ℝ)*l g ≤ (∑ g ∈ S, (m g:ℝ))*d + tails N d := by exact_mod_cast b
  simp only [div_mul_div_comm,←sum_div,tail,div_div]
  rw [←add_div]
  exact div_le_div_of_nonneg_right t (by positivity)

theorem necessary {p D : G → ℝ} {l : ℕ → G → ℕ}
    (lim : ∀ g, Tendsto (fun N => (l N g:ℝ)/√(N:ℝ)) atTop (𝓝 (D g)))
    (h : Attainable p l) : CutTest p D := by
  obtain ⟨m,co,real⟩ := h
  intro S _
  let z := level (∑ g ∈ S,p g)
  have pos : 0 ≤ z := level_nn _
  have r := radius_tends pos
  have left := tendsto_finset_sum S fun g _ => (co g).mul (lim g)
  have right := ((tendsto_finset_sum S fun g _ => co g).mul r).add (tail_tends pos r)
  exact le_of_tendsto_of_tendsto left right (real.mono fun N h => h.sum_bound (radius z N) S)

#print axioms necessary
end
end LongChains.Critical
