import TenStrips

open Finset Real Filter LongChains.Critical SymmetricChains
open scoped Classical Topology
noncomputable section
namespace Slots
set_option maxHeartbeats 1200000
variable {G I : Type} [Fintype G] [Fintype I] {L : ℕ} {p D : G → ℝ} {len : ℕ → G → ℕ}
    {b : Fin L → ℝ} {w : ℝ} {N q : ℕ}

structure Tracks (I : Type) [Fintype I] (length : I → ℕ) (N q : ℕ) where
  row : ∀ i, Fin (length i) → ℕ
  inc : ∀ i, StrictMono (row i)
  zone : ∀ i j, N/4 ≤ row i j ∧ row i j + N/4 ≤ N
  room : ∀ j : ℕ, (univ.filter fun i => ∃ l, row i l = j).card * width N ≤
    q * N.choose j

theorem make_tracks (c : G → ℕ) (B : Fin L → ℕ) (hb : ∀ i, (B i:ℝ) ≤ b i*q)
    (a : G → ℕ) (R : Fin L → Finset ℕ)
    (dis : Pairwise fun i j => Disjoint (R i) (R j))
    (zone : ∀ i, ∀ j ∈ R i,N/4 ≤ j ∧ j+N/4 ≤ N ∧ b i*(width N:ℝ) ≤ N.choose j)
    (cuts : ∀ S : Finset G, S.Nonempty → ∑ g ∈ S, c g*a g ≤
      ∑ j : (Σ i, ↥(R i)), min (B j.fst) (∑ g ∈ S,c g)) :
    Nonempty (Tracks (Copies c) (fun i => a i.fst) N q) := by
  let J := Σ i, ↥(R i)
  let k (j : J) := j.snd.val
  have ik : Function.Injective k := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have e : i=j := by
      by_contra ne
      have h : x.val = y.val := eq
      exact disjoint_left.mp (dis ne) x.property (h.symm ▸ y.property)
    subst j
    rw [show x=y from Subtype.ext eq]
  obtain ⟨v,iv,cap⟩ := arrange _ (fun j : J => B j.fst) (grouped_cut c a _ cuts)
  let T (i : Copies c) := univ.image (k ∘ v i)
  have size (i) : (T i).card = a i.fst := by
    unfold T
    rw [card_image_of_injective _ (ik.comp (iv i)),card_univ,Fintype.card_fin]
  let f (i) := (T i).orderEmbOfFin (size i)
  have has (i) (j) : f i j ∈ T i := orderEmbOfFin_mem _ _ _
  refine ⟨fun i => f i,fun _ => OrderEmbedding.strictMono _,?_,?_⟩
  · intro i j
    obtain ⟨l,_,e⟩ := mem_image.mp (has i j)
    dsimp only
    rw [← e]
    have u := zone _ _ (v i l).snd.property
    exact ⟨u.1,u.2.1⟩
  · intro j
    let U := univ.filter fun i => ∃ l, f i l = j
    change U.card * _ ≤ _
    by_cases e : ∃ w : J, k w = j
    · obtain ⟨t,rfl⟩ := e
      have small : U.card ≤ B t.fst := by
        refine (card_le_card ?_).trans (cap t)
        intro i h
        obtain ⟨l,hl⟩ := (mem_filter.mp h).2
        obtain ⟨x,_,e⟩ := mem_image.mp (has i l)
        exact mem_filter.mpr ⟨mem_univ _,x,ik (e.trans hl)⟩
      have bnd : (U.card:ℝ)*width N ≤ (q:ℝ)*N.choose (k t) := calc
        _ ≤ (b t.1*q)*width N := mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr small).trans (hb _)) (by positivity)
        _ = q*(b t.1*width N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (zone _ _ t.snd.property).2.2 (Nat.cast_nonneg _)
      exact_mod_cast bnd
    · have z : U = ∅ := by
        apply eq_empty_of_forall_not_mem
        intro i h
        obtain ⟨l,hl⟩ := (mem_filter.mp h).2
        obtain ⟨x,_,eq⟩ := mem_image.mp (has i l)
        exact e ⟨_,eq.trans hl⟩
      simp [z]

theorem tracks (lp : ∀ g, 0 < p g) (bp : ∀ i, 0 < b i)
    (ht : ∀ g, Tendsto (fun N => (len N g:ℝ)/√(N:ℝ)) atTop (𝓝 (D g)))
    (cuts : ∀ S : Finset G, S.Nonempty →
        ∑ g ∈ S, p g * D g < ∑ i, w * min (b i) (∑ g ∈ S, p g))
    (boxes : Boxes L b w) :
    ∃ (q : ℕ) (c : G → ℕ), 0 < q ∧ (∀ g, p g*q < c g) ∧
      ∀ᶠ N in atTop, Nonempty (Tracks (Copies c) (fun i => len N i.fst) N q) := by
  obtain ⟨q,c,B,hq,hc,hb,bounds⟩ := discretize lp bp cuts
  refine ⟨q,c,hq,hc,?_⟩
  filter_upwards [boxes,full_cuts c B ht bounds] with N e ok
  obtain ⟨R,dis,z⟩ := e
  exact make_tracks c B hb _ R dis (fun i => (z i).2) (ok _ (fun i => (z i).1))

#print axioms tracks
end Slots
