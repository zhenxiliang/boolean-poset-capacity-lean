import ProbHeightGap
import LongMiddle

/-! The two cases of the wide-layer obstruction. -/
namespace WideLayers
open BooleanExtensions Finset
open LongChains (middle start)
open scoped Classical
noncomputable section
variable {N t w M : ℕ} {f : Wide t w M → Cube (N+1)}

theorem pair_size (t w M : ℕ) : Fintype.card (Pair t w M) = t*w*M := by
  simp [Pair]; ring

private theorem separated (hf : Weak f) (hn : 2 ≤ N) (a b : Fin (N+1))
    (ap : a ∉ f (p t w M)) (bs : b ∈ f (s t w M)) (ab : a ≠ b) :
    t*w*M ≤ 3*2^(N-2) := by
  let U := ((univ : Cube (N+1)).erase a).erase b
  let F := univ.image (f ∘ X) ∪ univ.image (f ∘ Y)
  let Z := U.powerset.image (insert a)
  have dis : Disjoint (univ.image (f ∘ X)) (univ.image (f ∘ Y)) := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨j,_,e⟩ := mem_image.mp hw
    exact XY_ne i j (hf.1 e.symm)
  have fc : F.card = t*w*M + t*w*M := by
    rw [card_union_of_disjoint dis,card_image_of_injective _ (hf.1.comp X_inj),
      card_image_of_injective _ (hf.1.comp Y_inj),card_univ,pair_size]
  have zc : Z.card = 2^(N-1) := by
    have inj : Set.InjOn (fun A : Cube (N+1) => insert a A) (↑U.powerset : Set (Cube (N+1))) := by
      intro z hz y hy e
      have out : a ∉ U := by simp [U]
      have ax : a ∉ z := fun h => out (mem_powerset.mp hz h)
      have ay : a ∉ y := fun h => out (mem_powerset.mp hy h)
      simpa [ax,ay] using congrArg (fun V : Cube (N+1) => V.erase a) e
    have h : b ∈ (univ : Cube (N+1)).erase a := by simp [ab.symm]
    rw [card_image_of_injOn inj,card_powerset]
    simp [U,card_erase_of_mem h,card_erase_of_mem (mem_univ a)]
  have dz : Disjoint F Z := by
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hy
    rcases mem_union.mp hz with hx|hx
    · obtain ⟨i,_,e⟩ := mem_image.mp hx
      have inc : X i ≤ p t w M := lower _ _ _ i.2.1.isLt
      change f (X i) = insert a W at e
      exact ap (hf.2 inc (e.symm ▸ mem_insert_self a W))
    · obtain ⟨i,_,e⟩ := mem_image.mp hx
      have inc : s t w M ≤ Y i := upper _ _ _ (Nat.le_add_right t _)
      have m : b ∈ insert a W := e ▸ hf.2 inc bs
      have out : b ∉ U := by simp [U]
      exact out (mem_powerset.mp hw ((mem_insert.mp m).resolve_left ab.symm))
  have size := card_le_univ (F ∪ Z)
  rw [card_union_of_disjoint dz,fc,zc,Fintype.card_finset,Fintype.card_fin] at size
  rw [show N+1=N-2+3 by omega,show N-1=N-2+1 by omega,pow_add 2 (N-2) 3,pow_succ] at size
  norm_num at size
  omega

private theorem single (hf : Weak f) (a : Fin (N+1))
    (ap : a ∉ f (p t w M)) (bs : a ∈ f (s t w M))
    (all : ∀ i, i ≠ a → i ∈ f (p t w M)) (none : ∀ i, i ≠ a → i ∉ f (s t w M))
    (size : gap t w ≤ N-1) (hn : 2 ≤ N) :
    t*w*M ≤ 2^N-2-middle N (gap t w) := by
  have pq' : f (p t w M) ⊂ f (q t w M) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hf.2 pq.le,hf.1.ne pq.ne⟩
  have rs' : f (r t w M) ⊂ f (s t w M) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hf.2 rs.le,hf.1.ne rs.ne⟩
  have top : f (q t w M) = univ := by
    obtain ⟨i,hi,out⟩ := exists_of_ssubset pq'
    have : i = a := by_contra (fun e => out (all i e))
    subst i
    exact eq_univ_iff_forall.mpr fun i => by
      by_cases h : i = a
      · exact h.symm ▸ hi
      · exact pq'.1 (all i h)
  have bot : f (r t w M) = ∅ := by
    obtain ⟨i,hi,out⟩ := exists_of_ssubset rs'
    have : i = a := by_contra (fun e => none i e hi)
    subst i
    exact eq_empty_of_forall_not_mem fun i h =>
      none i (fun eq => out (eq ▸ h)) (rs'.1 h)
  let U := (univ : Cube (N+1)).erase a
  let F := fun x => (f x).erase a
  have ve (i : Fin M) (j : Fin (2*t)) (b : Fin w) :
      a ∈ f (point i j b) ↔ t ≤ j.val := by
    refine ⟨fun h => le_of_not_gt (fun e => ap (hf.2 (lower _ _ _ e) h)),
      fun h => hf.2 (upper _ _ _ h) bs⟩
  have same (x y) (bit : a ∈ f x ↔ a ∈ f y) (eq : F x = F y) : x = y := by
    apply hf.1
    ext i
    by_cases h : i = a
    · subst i;exact bit
    · have z : i ∈ F x ↔ i ∈ F y := by rw [eq]
      simpa [F,h] using z
  have xbit (e : Pair t w M) : a ∉ f (X e) := fun h => (not_le.mpr e.2.1.isLt) ((ve _ _ _).mp h)
  have ybit (e : Pair t w M) : a ∈ f (Y e) := (ve _ _ _).mpr (Nat.le_add_right t _)
  have xi : Function.Injective (F ∘ X) := fun i j h =>
    X_inj (same _ _ (iff_of_false (xbit i) (xbit j)) h)
  have yi : Function.Injective (F ∘ Y) := fun i j h =>
    Y_inj (same _ _ (iff_of_true (ybit i) (ybit j)) h)
  have rise (e : Pair t w M) : (F (X e)).card + gap t w ≤ (F (Y e)).card := by
    let G := fun j b => F (point e.1 j b)
    have inj (j) : Function.Injective (G j) := by
      intro b c eq
      exact (point_eq (same _ _ ((ve e.1 j b).trans (ve e.1 j c).symm) eq)).2.2
    have mo (j k) (l : j < k) (b c : Fin w) : G j b ⊆ G k c :=
      erase_subset_erase a (hf.2 (point_lt _ _ _ l _ _).le)
    exact accumulated G inj mo (left e.2.1) (right e.2.1) (Nat.add_comm _ _) _ _
  let l := start N (gap t w)
  have pl : 1 ≤ l := by unfold l start;omega
  have up : l+gap t w ≤ N := by unfold l start;omega
  have cu : U.card = N := by simp [U,card_erase_of_mem]
  have sub (x) : F x ⊆ U := erase_subset_erase _ (subset_univ _)
  have lo (e) : (F ∘ X) e ∉ ({∅} : Finset (Cube (N+1))) := by
    intro h
    have eq : F (X e) = F (r t w M) := (mem_singleton.mp h).trans (by simp [F,bot])
    have bad := same _ _ (iff_of_false (xbit e) (by simp [bot])) eq
    cases congrArg old bad
  have hi (e) : (F ∘ Y) e ∉ ({U} : Finset (Cube (N+1))) := by
    intro h
    have eq : F (Y e) = F (q t w M) := (mem_singleton.mp h).trans (by simp [F,top,U])
    have bad := same _ _ (iff_of_true (ybit e) (by simp [top])) eq
    cases congrArg old bad
  have b := RankCut.cut (l:=l) (u:=l+gap t w) cu cu (by omega) (by omega)
    (F ∘ X) (F ∘ Y) xi yi (fun _ => sub _) (fun _ => sub _)
    (fun e h => Nat.le_trans (Nat.add_le_add_right h _) (rise e)) {∅} {U}
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp;omega⟩))
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,cu.symm ▸ up⟩))
    lo hi
  rw [pair_size,card_singleton,card_singleton] at b
  unfold middle
  unfold l at b
  omega

def threshold (N t w : ℕ) :=
  max (3*2^(N-2)) (2^N-2-middle N (gap t w))

theorem obstruction (ht : 2 ≤ t) (hw : 2 ≤ w)
    (size : gap t w ≤ N-1) (adm : Admits (Wide t w M) (N+1)) :
    t*w*M ≤ threshold N t w := by
  obtain ⟨f,hf⟩ := adm
  have g : 0 < gap t w := Nat.mul_pos (by omega) (Nat.clog_pos (by decide) hw)
  have hn : 2 ≤ N := by omega
  obtain ⟨a,_,ap⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨hf.2 pq.le,hf.1.ne pq.ne⟩)
  obtain ⟨b,bs,_⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨hf.2 rs.le,hf.1.ne rs.ne⟩)
  by_cases ex : ∃ i j, i ∉ f (p t w M) ∧ j ∈ f (s t w M) ∧ i ≠ j
  · obtain ⟨i,j,hi,hj,h⟩ := ex
    exact le_max_of_le_left (separated hf hn i j hi hj h)
  have e : a = b := by_contra (fun h => ex ⟨a,b,ap,bs,h⟩)
  subst b
  apply le_max_of_le_right
  exact single hf a ap bs (fun i hi => by_contra (fun k => ex ⟨i,a,k,bs,hi⟩))
    (fun i hi k => ex ⟨a,i,ap,k,hi.symm⟩) size hn

def copies (N t w : ℕ) := threshold N t w / (t*w) + 1

theorem impossible (ht : 2 ≤ t) (hw : 2 ≤ w) (size : gap t w ≤ N-1) :
    ¬Admits (Wide t w (copies N t w)) (N+1) := by
  intro h
  exact not_le_of_gt (Nat.lt_mul_div_succ _ (show 0 < t*w by
    have : 0 < t := by omega
    have : 0 < w := by omega
    positivity)) (obstruction ht hw size h)

#print axioms obstruction
#print axioms impossible
end
end WideLayers
