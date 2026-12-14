import BlocksQueue

/-!
# From fractional prefix loads to weak embeddings

GPT、甄喜亮、胡涵
-/

namespace Blocks
open BooleanExtensions Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I]
variable {A : Set P} (idx : A → I) {r m h : ℕ} {L : ℝ}
variable {g : P → Cube r} {w : I → (P → Cube r) → ℝ}

omit [Fintype I] in
theorem glue (hd : Decomposition idx h) (key : OnSkeleton A g)
    (f : I → P → Cube r)
    (valid : ∀ i, Monotone (f i) ∧ ∀ z, z ∉ A → f i z = g z)
    (z : A → Cube m) (mid : ∀ x, z x ≠ ∅ ∧ z x ≠ univ) (mono : Monotone z)
    (inj : ∀ x y : A, f (idx x) x = f (idx y) y → z x = z y → x = y) :
    Admits P (r+m) := by
  let e : Fin r ⊕ Fin m ≃ Fin (r+m) := Fintype.equivOfCardEq (by simp)
  let b := BooleanExtensions.split e
  let F := fun x : P => if hx : x ∈ A then (f (idx ⟨x,hx⟩) x,z ⟨x,hx⟩)
    else (g x,tailBits A x m)
  have yes (x : P) (hx : x ∈ A) : F x = (f (idx ⟨x,hx⟩) x,z ⟨x,hx⟩) := dif_pos hx
  have no (x : P) (hx : x ∉ A) : F x = (g x,tailBits A x m) := dif_neg hx
  have dis (x : A) (y) : z x ≠ tailBits A y m := by
    unfold tailBits
    split
    · exact (mid x).2
    · exact (mid x).1
  refine ⟨fun x => b.symm (F x),?_,?_⟩
  · intro x y he
    have a := b.symm.injective he
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [yes _ hx,yes _ hy,Prod.mk.injEq] at a
      exact congrArg Subtype.val (inj ⟨x,hx⟩ ⟨y,hy⟩ a.1 a.2)
    · rw [yes _ hx,no _ hy] at a
      exact (dis ⟨x,hx⟩ y (congrArg Prod.snd a)).elim
    · rw [no _ hx,yes _ hy] at a
      exact (dis ⟨y,hy⟩ x (congrArg Prod.snd a.symm)).elim
    · rw [no _ hx,no _ hy] at a
      exact key.1 hx hy (congrArg Prod.fst a)
  · intro x y he
    rw [split_le e]
    simp only [b,Equiv.apply_symm_apply]
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [yes _ hx,yes _ hy,hd.component ⟨x,hx⟩ ⟨y,hy⟩ he]
      exact ⟨(valid _).1 he,mono (show (⟨x,hx⟩ : A) ≤ ⟨y,hy⟩ from he)⟩
    · rw [yes _ hx,no _ hy,← (valid (idx ⟨x,hx⟩)).2 _ hy,tailBits,
        if_pos (show ∃ a ∈ A, a ≤ y from ⟨x,hx,he⟩)]
      exact ⟨(valid _).1 he,subset_univ _⟩
    · have bot : ¬∃ a ∈ A, a ≤ x := by
        rintro ⟨a,ha,ax⟩
        exact hx (hd.clean ⟨a,ha⟩ ⟨y,hy⟩ x ax he)
      rw [no _ hx,yes _ hy,← (valid (idx ⟨y,hy⟩)).2 _ hx,tailBits,if_neg bot]
      exact ⟨(valid _).1 he,empty_subset _⟩
    · rw [no _ hx,no _ hy]
      refine ⟨key.2 hx hy he,?_⟩
      dsimp only
      unfold tailBits
      split
      · rename_i h
        obtain ⟨a,ha,ax⟩ := h
        rw [if_pos (show ∃ a ∈ A, a ≤ y from ⟨a,ha,ax.trans he⟩)]
      · exact empty_subset _

omit [PartialOrder P] in
theorem window_count (f : I → P → Cube r) (cond : I → Prop) [DecidablePred cond]
    (v : Cube r) :
    ∑ i, (if cond i then demand idx i (f i) v else 0) =
      ((univ.filter fun x : A => f (idx x) x = v ∧ cond (idx x)).card : ℝ) := by
  let X := univ.filter fun x : A => f (idx x) x = v ∧ cond (idx x)
  have eq (i : I) : (if cond i then demand idx i (f i) v else 0) =
      ((X.filter fun x => idx x = i).card : ℝ) := by
    by_cases c : cond i
    · rw [if_pos c,demand]
      congr 2
      ext x
      by_cases e : idx x = i <;> simp [X,e,c]
    · have nil : X.filter (fun x => idx x = i) = ∅ := by
        ext x
        by_cases e : idx x = i <;> simp [X,e,c]
      rw [if_neg c,nil,card_empty,Nat.cast_zero]
  simp only [eq]
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter _ univ idx]
  simp [X]

/-- The stronger finite sufficient condition with one queue per prefix.
This result does not require an optimal LP solution. -/
theorem pack (hd : Decomposition idx h) (hf : Feasible idx g w L)
    (hL : 0 < L) (hm : 2 ≤ m)
    (space : ⌈L⌉₊ + m.choose (m/2) * ((r+1)*(2^r*h)) + 2 ≤ 2^m) :
    Admits P (r+m) := by
  have hu (i : I) (f : P → Cube r) (v : Cube r) : demand idx i f v ∈ Set.Icc 0 (h:ℝ) := by
    refine ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (le_trans (card_le_card ?_) (hd.small i))⟩
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩
  have cap (v) : load (demand idx) w v ≤ (⌈L⌉₊:ℝ) := by
    have p : 0 ≤ occupied A g v := Nat.cast_nonneg _
    exact (le_add_of_nonneg_left p).trans ((hf.bound v).trans (Nat.le_ceil _))
  obtain ⟨t,f,ht,bound⟩ :=
    windows (demand idx) w hf.prob h _ (Nat.ceil_pos.mpr hL) hu cap
  have valid (i) := hf.valid i (f i) (ht i).2.2
  let v := fun x : A => f (idx x) x.val
  have mono : Monotone v := by
    intro x y hxy
    dsimp only [v]
    rw [hd.component x y hxy]
    exact (valid _).1 hxy
  let τ := fun x : A => t (idx x)
  have spec (x : A) : 0 < τ x ∧ τ x ≤ ⌈L⌉₊ := ⟨(ht _).1,(ht _).2.1⟩
  have sync (x y : A) (hxy : x ≤ y) : τ x = τ y := congrArg t (hd.component x y hxy)
  have wc (a b : ℕ) (ab : a ≤ b) (bt : b ≤ ⌈L⌉₊) (u : Cube r) :
      (univ.filter fun x => v x = u ∧ a < τ x ∧ τ x ≤ b).card + a ≤ b + 2^r*h := by
    have e := bound a b ab bt u
    rw [window_count idx f (fun i => a < t i ∧ t i ≤ b),
      Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at e
    have z : (((univ.filter fun x => v x = u ∧ a < τ x ∧ τ x ≤ b).card):ℝ) + a ≤
        (b:ℝ) + 2^r*h := by
      dsimp only [v,τ]
      linarith
    exact_mod_cast z
  obtain ⟨z,mid,mz,inj⟩ := suffix τ v mono spec sync wc hm space
  exact glue idx hd hf.key f valid z mid mz inj

#print axioms glue
#print axioms pack

/-- Any fractional solution gives the Hall inequalities, regardless of h.
Using them alone is sufficient when the outside is an antichain. -/
theorem hall (hf : Feasible idx g w L) (cap : L ≤ (2:ℝ)^m) :
    Capacity A g m := by
  intro J
  let U := region A g J
  let R (i : I) := J.filter fun x => idx x = i
  have row (i : I) (f : P → Cube r) (p : 0 < w i f) :
      ((R i).card:ℝ) ≤ ∑ v ∈ U, demand idx i f v := by
    obtain ⟨mo,valid⟩ := hf.valid i f p
    unfold demand
    rw [← Nat.cast_sum]
    simp only [← filter_filter]
    rw [sum_card_fiberwise_eq_card_filter _ _ (fun x : A => f x.val)]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨jx,e⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,
      (mem_reg A g J _).mpr ⟨x,jx,?_⟩⟩
    intro y hy
    rw [← valid y hy]
    exact ⟨fun h => mo h,fun h => mo h⟩
  have total : (J.card : ℝ) ≤ ∑ v ∈ U, load (demand idx) w v := by
    have e : ∑ i, (R i).card = J.card := by
      unfold R
      rw [sum_card_fiberwise_eq_card_filter _ univ idx]
      simp
    unfold load
    rw [← e,Nat.cast_sum,sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm]
    calc
      _ = ∑ f, w i f * ((R i).card:ℝ) := by rw [← sum_mul,hf.prob.2,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro f _
        rw [← mul_sum]
        rcases (hf.prob.1 i f).eq_or_lt with z|p
        · rw [← z,zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left (row i f p) p.le
  have k : ∑ v ∈ U, occupied A g v = (hits A g J : ℝ) := by
    unfold occupied
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    rfl
  have ub := sum_le_sum (s := U) (fun v _ => (hf.bound v).trans cap)
  rw [sum_add_distrib,k,sum_const,nsmul_eq_mul] at ub
  have last := le_trans (add_le_add_right total (hits A g J : ℝ))
    (show (∑ v ∈ U, load (demand idx) w v) + hits A g J ≤ U.card * (2:ℝ)^m by
      rw [add_comm]; exact ub)
  exact_mod_cast last

omit [Fintype I] in
theorem singleton_independent (hd : Decomposition idx 1) : Independent A := by
  intro x y hx hy le
  let a : A := ⟨x,hx⟩
  let b : A := ⟨y,hy⟩
  have e : idx a = idx b := hd.component a b le
  have eq := card_le_one.mp (hd.small (idx b)) a
    (mem_filter.mpr ⟨mem_univ _,e⟩) b (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  exact congrArg Subtype.val eq

theorem singleton_pack (hd : Decomposition idx 1) (hf : Feasible idx g w L)
    (cap : L ≤ (2:ℝ)^m) : Admits P (r+m) :=
  expand_capacity A (singleton_independent idx hd) g hf.key (hall idx hf cap)

private theorem big_pow (h p : ℕ) (hh : 2 ≤ h) : p ≤ h^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have a : 0 < h^p := Nat.pow_pos (by omega)
    rw [pow_succ]
    nlinarith

theorem load_pos [Nonempty P] (hf : Feasible idx g w L) : 0 < L := by
  by_contra! he
  have ez (v : Cube r) : occupied A g v + load (demand idx) w v ≤ 0 :=
    (hf.bound _).trans he
  have low := sum_nonpos (s := univ) fun v _ => ez v
  rw [sum_add_distrib,total_demand idx w hf.prob] at low
  have p : (0:ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  have sum : (∑ v, occupied A g v) + Fintype.card A = (Fintype.card P : ℝ) := by
    unfold occupied skeleton
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    rw [filter_true_of_mem (fun x _ => mem_univ _)]
    change _ + (Fintype.card {x : P // x ∈ A} : ℝ) = _
    rw [Fintype.card_subtype,add_comm,← Nat.cast_add,
      filter_card_add_filter_neg_card_eq_card,card_univ]
  linarith

/-- Formula (7). F is arbitrary, so this includes the count of all nonzero
load vectors without requiring an enumeration of those vectors. -/
theorem seven [Nonempty P] (hd : Decomposition idx h) (hh : 1 ≤ h)
    (hf : Feasible idx g w L) (F : ℕ)
    (space : L + ((2^r*h + 2 + (F+1)*h^(2^r) +
       2*(h*(r+1))*h^(2^r)*(m.choose (m/2) + F + 1) : ℕ) : ℝ) ≤ (2:ℝ)^m) :
    Admits P (r+m) := by
  have non := load_pos idx hf
  have easy : L ≤ (2:ℝ)^m := by
    exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) space
  rcases hh.eq_or_lt with h1|h2
  · subst h
    exact singleton_pack idx hd hf easy
  let W := m.choose (m/2)
  let loss := 2^r*h + 2 + (F+1)*h^(2^r) + 2*(h*(r+1))*h^(2^r)*(W + F + 1)
  have z : ⌈L⌉₊ + loss ≤ 2^m := by
    have c : L + (loss:ℝ) ≤ ((2^m:ℕ):ℝ) := by push_cast; simpa [loss,W] using space
    have l : loss ≤ 2^m := Nat.cast_le (α := ℝ) |>.mp (by linarith)
    apply Nat.le_sub_iff_add_le l |>.mp
    rw [Nat.ceil_le,Nat.cast_sub l]
    linarith
  have val : W*((r+1)*(2^r*h)) ≤ 2*(h*(r+1))*h^(2^r)*(W+F+1) := by
    calc
      _ = (h*(r+1))*2^r*W := by ring
      _ ≤ _ := Nat.mul_le_mul
          (Nat.mul_le_mul (by omega) (big_pow h _ h2)) (by omega)
  have a : ⌈L⌉₊ + W*((r+1)*(2^r*h)) + 2 ≤ 2^m := by
    unfold loss at z
    omega
  have hm : 2 ≤ m := by
    have cp := Nat.ceil_pos.mpr non
    apply Nat.le_of_not_gt
    intro t
    have e : m = 0 ∨ m = 1 := by omega
    have pm : 2^m ≤ 2 := by rcases e with e|e <;> rw [e] <;> decide
    omega
  exact pack idx hd hf non hm a

#print axioms hall
#print axioms singleton_pack
#print axioms seven

end
end Blocks
