import OrdRank

/-!
# Filling empty ranks

Choose a schedule maximizing the number of occupied ranks. Moving one
point into a neighboring gap preserves strict order. By optimality it
must create another gap. Walking this gap toward a repeated rank proves
that every maximizing schedule occupies every rank when h ≤ |P|.
-/
namespace OrdRanks
open Finset BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {P : Type} [Fintype P] [PartialOrder P] {h : ℕ} {a : Fin h → ℕ}

def Most (t : P → Fin h) (a : Fin h → ℕ) :=
  FitsRanks t a ∧ ∀ u : P → Fin h, FitsRanks u a →
    (univ.image u).card ≤ (univ.image t).card

theorem slide (p : ∀ i, 0 < a i) {t : P → Fin h} (mt : Most t a)
    {i j : Fin h} (gap : ∀ x, t x ≠ i) (adj : i.val+1 = j.val ∨ j.val+1 = i.val) :
    ∃ u : P → Fin h, Most u a ∧ (∀ x, u x ≠ j) ∧ (∀ x, t x ≠ j → u x = t x) ∧
      ∀ x y, t x = j → t y = j → x = y := by
  by_cases used : ∃ x, t x = j
  · obtain ⟨x,hx⟩ := used
    let u : P → Fin h := fun y => if y = x then i else t y
    have hu : FitsRanks u a := by
      constructor
      · intro y z hyz
        have lt := mt.1.1 hyz
        have l := gap y
        have r := gap z
        unfold u
        split <;> split <;> subst_vars <;> omega
      intro k
      by_cases eq : k = i
      · subst k
        refine le_trans (card_le_one.mpr ?_) (p i)
        intro y hy z hz
        have ex (y : P) (ey : u y = i) : y = x := by
          by_contra ne
          exact gap y ((if_neg ne : u y = t y).symm.trans ey)
        exact (ex y (mem_filter.mp hy).2).trans (ex z (mem_filter.mp hz).2).symm
      refine le_trans (card_le_card ?_) (mt.1.2 k)
      intro y hy
      obtain ⟨m,e⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨m,?_⟩
      unfold u at e
      split at e
      · exact (eq e.symm).elim
      exact e
    let s := (univ.erase x).image t
    have it : univ.image t = insert j s := by
      rw [← hx]
      exact (by rw [← image_insert,insert_erase (mem_univ x)] : univ.image t =
        insert (t x) ((univ.erase x).image t))
    have iu : univ.image u = insert i s := by
      have et : (univ.erase x).image u = s := by
        exact image_congr (fun y hy => if_neg (mem_erase.mp hy).1)
      rw [← et,← (show u x = i from if_pos rfl),←image_insert,insert_erase (mem_univ x)]
    have ni : i ∉ s := by
      intro e
      obtain ⟨z,_,hz⟩ := mem_image.mp e
      exact gap z hz
    have nj : j ∉ s := by
      intro e
      have l := mt.2 u hu
      rw [it,iu,card_insert_of_not_mem ni,insert_eq_of_mem e] at l
      omega
    refine ⟨u,⟨hu,fun v hv => (mt.2 v hv).trans (by
      rw [it,iu,card_insert_of_not_mem ni,card_insert_of_not_mem nj])⟩,?_,?_,?_⟩
    · intro y e
      have m : j ∈ univ.image u := mem_image.mpr ⟨y,mem_univ _,e⟩
      rw [iu] at m
      rcases mem_insert.mp m with eq|h
      · omega
      exact nj h
    · exact fun y ne => if_neg (fun e : y = x => ne (e.symm ▸ hx))
    have same (y : P) (e : t y = j) : y = x := by
      by_contra ne
      exact nj (mem_image.mpr ⟨y,mem_erase.mpr ⟨ne,mem_univ _⟩,e⟩)
    exact fun y z ey ez => (same y ey).trans (same z ez).symm
  exact ⟨t,mt,not_exists.mp used,fun _ _ => rfl,fun x _ e _ => (used ⟨x,e⟩).elim⟩

theorem no_repeat (p : ∀ i, 0 < a i) {t : P → Fin h} (mt : Most t a)
    {i : Fin h} (gap : ∀ x, t x ≠ i) : Function.Injective t := by
  suffices aux : ∀ d : ℕ, ∀ t : P → Fin h, Most t a → ∀ i : Fin h, (∀ x, t x ≠ i) →
      ∀ x y, t x = t y → (t x).val - i.val + (i.val - (t x).val) ≤ d → x = y by
    exact fun _ _ e => aux _ _ mt i gap _ _ e le_rfl
  intro d
  induction d with
  | zero =>
    intro t mt i gap x y e hd
    have := gap x
    omega
  | succ d ih =>
    intro t mt i gap x y e hd
    have ne := gap x
    obtain ⟨j,hj,hj'⟩ : ∃ j : Fin h, (i.val+1 = j.val ∨ j.val+1 = i.val) ∧
        (t x).val - j.val + (j.val - (t x).val) ≤ d := by
      by_cases l : i < t x
      · exact ⟨⟨i.val+1,by omega⟩,.inl rfl,by dsimp; omega⟩
      exact ⟨⟨i.val-1,by omega⟩,.inr (by dsimp; omega),by dsimp; omega⟩
    obtain ⟨u,mu,gu,eu,uniq⟩ := slide p mt gap hj
    by_cases m : t x = j
    · exact uniq x y m (e.symm.trans m)
    exact ih u mu j gu x y (by rw [eu x m,eu y (e ▸ m),e]) (by rw [eu x m]; exact hj')

theorem fill (p : ∀ i, 0 < a i) (size : h ≤ Fintype.card P)
    (fit : ∃ t : P → Fin h, FitsRanks t a) :
    ∃ t : P → Fin h, FitsRanks t a ∧ ∀ i, 0 < count t i := by
  obtain ⟨u,hu⟩ := fit
  let S := univ.filter (fun t : P → Fin h => FitsRanks t a)
  have hn : S.Nonempty := ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  obtain ⟨t,ht,hd⟩ := exists_max_image S (fun t => (univ.image t).card) hn
  have m : Most t a := ⟨(mem_filter.mp ht).2,fun v hv => hd v (mem_filter.mpr ⟨mem_univ _,hv⟩)⟩
  refine ⟨t,m.1,?_⟩
  intro i
  by_contra ne
  have gap (x : P) (e : t x = i) := ne (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
  have l := (card_lt_iff_ne_univ (univ.image t)).mpr (by
    intro e
    obtain ⟨x,_,ex⟩ := mem_image.mp (show i ∈ univ.image t by rw [e]; apply mem_univ)
    exact gap x ex)
  rw [card_image_of_injective _ (no_repeat p m gap),card_univ,Fintype.card_fin] at l
  omega

variable {N m : ℕ}

def Profile (N : ℕ) (a b : Fin h → ℕ) :=
  (∀ i, 0 < a i) ∧ (∀ i, a i ≤ b i) ∧ (∑ i, a i) = N

def profiles (N : ℕ) (b : Fin h → ℕ) : Finset (Fin h → ℕ) :=
  (Fintype.piFinset (fun i => range (b i+1))).filter (fun a => Profile N a b)

theorem mem_profiles {b : Fin h → ℕ} : a ∈ profiles N b ↔ Profile N a b := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact Fintype.mem_piFinset.mpr (fun i => mem_range.mpr (Nat.lt_succ_of_le (h.2.1 i)))

def G (N m : ℕ) := (profiles N (bin m)).sup D

theorem D_le_G {a : Fin (m+1) → ℕ} (prof : Profile N a (bin m)) : D a ≤ G N m :=
  le_sup (f := D) (mem_profiles.mpr prof)

theorem dim_le_G (f : Feasible P m) (s : m+1 ≤ Fintype.card P) :
    dim P ≤ G (Fintype.card P) m := by
  obtain ⟨t,⟨ht,hc⟩,p⟩ := fill (bin_pos m) s f
  have maps : Into P (K (count t)) := ranks_iff.mp ⟨t,ht,fun _ => le_rfl⟩
  exact (into_dim maps).trans ((dim_K p).le.trans (D_le_G ⟨p,hc,count_sum t⟩))

theorem rank_bounds (P : Type) [Fintype P] [PartialOrder P] (p : 0 < Fintype.card P) :
    rho P + 1 ≤ Fintype.card P ∧ Fintype.card P ≤ 2^(rho P) ∧
    Nat.clog 2 (Fintype.card P) ≤ rho P ∧ rho P ≤ dim P ∧ dim P ≤ G (Fintype.card P) (rho P) := by
  have le := (rho_le_dim P).trans (dim_lt_size P)
  have s : rho P + 1 ≤ Fintype.card P := by omega
  have v := volume (rho_spec P)
  exact ⟨s,v,(Nat.le_pow_iff_clog_le (by decide)).mp v,rho_le_dim P,dim_le_G (rho_spec P) s⟩

#print axioms fill
#print axioms rank_bounds
end
end OrdRanks
