import BlocksLP

/-! Arbitrary global couplings give LP certificates, even when the sampled
prefix includes more coordinates than are allowed at the optimum. -/
namespace Blocks
open BooleanExtensions Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {P I Ω : Type} [PartialOrder P] [Fintype P] [Fintype I] [Fintype Ω]
    {A : Set P} (idx : A → I) {n : ℕ} {L : ℝ}

def countAll (F : P → Cube n) (v : Cube n) : ℝ :=
  (univ.filter fun x => F x = v).card

theorem mix (g : P → Cube n) (key : OnSkeleton A g)
    (p : Ω → ℝ) (pos : ∀ t, 0 ≤ p t) (one : ∑ t, p t = 1)
    (F : Ω → P → Cube n) (mono : ∀ t, Monotone (F t))
    (fix : ∀ t x, x ∉ A → F t x = g x)
    (bound : ∀ v, ∑ t, p t * countAll (F t) v ≤ L) :
    ∃ w, Feasible idx g w L := by
  let w : I → (P → Cube n) → ℝ := fun _ f => ∑ t, if F t = f then p t else 0
  refine ⟨w,key,⟨?_,?_⟩,?_,?_⟩
  · intro i f
    exact sum_nonneg fun t _ => by split;exact pos _;exact le_rfl
  · intro i
    unfold w
    rw [sum_comm]
    simpa using one
  · intro i f h
    obtain ⟨t,_,ne⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    split at ne
    · rename_i e
      exact e ▸ And.intro (mono t) (fix t)
    exact (ne rfl).elim
  intro v
  have oc t : occupied A (F t) v = occupied A g v := by
    unfold occupied
    rw [filter_congr (s:=skeleton A) (p:=fun x => F t x = v) (q:=fun x => g x = v)
      (fun x hx => by dsimp only; rw [fix t x ((mem_sk _ _).mp hx)])]
  have l (i : I) : ∑ f, w i f * demand idx i f v = ∑ t, p t * demand idx i (F t) v := by
    simp only [w,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  have c (t) : countAll (F t) v = occupied A g v + ∑ i, demand idx i (F t) v := by
    simpa only [countAll,load,pureRows,ite_mul,one_mul,zero_mul,sum_ite_eq,
      mem_univ,ite_true,oc] using (pure_load idx (F t) v).symm
  have b := bound v
  simp only [c,mul_add,sum_add_distrib,← sum_mul,one,one_mul,mul_sum] at b
  simp only [load,l]
  rw [sum_comm]
  exact b

theorem mixture_bound (g : P → Cube n) (key : OnSkeleton A g)
    (p : Ω → ℝ) (pos : ∀ t, 0 ≤ p t) (one : ∑ t, p t = 1)
    (F : Ω → P → Cube n) (mono : ∀ t, Monotone (F t))
    (fix : ∀ t x, x ∉ A → F t x = g x)
    (bound : ∀ v, ∑ t, p t * countAll (F t) v ≤ L) :
    Lambda idx ≤ 2^n * L := by
  obtain ⟨K,hk,sep⟩ := small_key g (skeleton A)
    (fun _ hx _ hy => key.1 ((mem_sk _ _).mp hx) ((mem_sk _ _).mp hy))
  let e := KeyEquiv K
  let π := BooleanExtensions.split e
  let f (Y : Cube n) := (π Y).1
  have le : Monotone f := fun _ _ h => ((split_le _ _ _).mp h).1
  have valid : OnSkeleton A (f ∘ g) := by
    refine ⟨?_,fun _ _ x y l => le (key.2 x y l)⟩
    intro x y hx hy eq
    apply sep x ((mem_sk _ _).mpr hx) y ((mem_sk _ _).mpr hy)
    intro i hi
    obtain ⟨a,rfl⟩ := key_hits K i hi
    let l := fun a => KeyEquiv K (.inl a)
    change takeBits l (g x) = takeBits l (g y) at eq
    rw [← take_mem l (g x) a,eq,take_mem]
  have b (v : Cube K.card) :
      ∑ t, p t * countAll (f ∘ F t) v ≤ (2:ℝ)^(n-K.card)*L := by
    let W := univ.filter fun Y => f Y = v
    have cw : W.card = 2^(n-K.card) := by
      have c : W.card = (({v}:Finset (Cube K.card)) ×ˢ
          (univ : Finset (Cube (n-K.card)))).card := by
        apply card_equiv π
        intro Y
        simp only [W,mem_filter,mem_univ,true_and,mem_product,mem_singleton,and_true,f]
      simpa [Cube] using c
    have sum (t) : countAll (f ∘ F t) v = ∑ y ∈ W, countAll (F t) y := by
      unfold countAll
      rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
      simp [W]
    simp only [sum,mul_sum]
    rw [sum_comm]
    exact (sum_le_sum (fun y _ => bound y)).trans
      (by rw [sum_const,nsmul_eq_mul,cw,Nat.cast_pow,Nat.cast_ofNat])
  obtain ⟨w,hf⟩ := mix idx _ valid p pos one (fun t => f ∘ F t)
    (fun t => le.comp (mono t)) (fun t x h => congrArg f (fix t x h)) b
  have size : K.card ≤ n := by simpa using card_le_univ K
  apply Lambda_le
  exact ⟨K.card,hk,_,_,_,hf,by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le size]⟩
end
end Blocks
