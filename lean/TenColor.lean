import TenFloat
import TenOpt

/-! A uniform colouring upper bound for arbitrary component sizes.
No bounded skeleton hypothesis occurs. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Blocks
set_option maxHeartbeats 1200000

variable {I X Y : Type} [Fintype I] [Fintype X] {b r h t : ℕ}

omit [Fintype I] in
theorem greedy_binary (G : I → Finset I) (sym : ∀ i j, i ∈ G j → j ∈ G i)
    (small : ∀ i, (G i).card < 2^t) (S : Finset I) :
    ∃ f : I → Cube t, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i ∈ G j → f i ≠ f j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨f,hf⟩ := ih
    have l : ((G a).image f).card < (univ : Finset (Cube t)).card := by
      rw [card_univ,Fintype.card_finset,Fintype.card_fin]
      exact lt_of_le_of_lt card_image_le (small a)
    obtain ⟨c,_,hc⟩ := exists_mem_not_mem_of_card_lt_card l
    refine ⟨fun i => if i = a then c else f i,?_⟩
    intro i hi j hj ne e
    dsimp only
    by_cases ia : i = a
    · subst i
      rw [if_pos rfl,if_neg (Ne.symm ne)]
      exact fun he => hc (mem_image.mpr ⟨j,sym a j e,he.symm⟩)
    by_cases ja : j = a
    · subst j
      rw [if_neg ia,if_pos rfl]
      exact fun he => hc (mem_image.mpr ⟨i,e,he⟩)
    rw [if_neg ia,if_neg ja]
    exact hf i ((mem_insert.mp hi).resolve_left ia) j
      ((mem_insert.mp hj).resolve_left ja) ne e

/-- Greedy colouring of the graph of fibres sharing at least one label. -/
theorem conflict_colour [DecidableEq Y] (i : X → I) (v : X → Y)
    (siz : ∀ a, (univ.filter fun x => i x = a).card ≤ h)
    (cap : ∀ y, (univ.filter fun x => v x = y).card ≤ b)
    (room : h*(b-1) < 2^t) :
    ∃ c : I → Cube t, ∀ x y : X, v x = v y → c (i x) = c (i y) → i x = i y := by
  let S a := univ.filter fun x => i x = a
  let T x := (univ.filter fun y => v y = v x).erase x
  let G a := (((S a).biUnion T).image i).erase a
  have mem (a d : I) : d ∈ G a ↔
      d ≠ a ∧ ∃ x y, i x = a ∧ i y = d ∧ v x = v y := by
    constructor
    · intro hd
      obtain ⟨ne,z⟩ := mem_erase.mp hd
      obtain ⟨y,hy,ey⟩ := mem_image.mp z
      obtain ⟨x,hx,e⟩ := mem_biUnion.mp hy
      exact ⟨ne,x,y,(mem_filter.mp hx).2,ey,(mem_filter.mp (mem_erase.mp e).2).2.symm⟩
    · rintro ⟨ne,x,y,hx,hy,e⟩
      have yx : y ≠ x := fun eq => ne (hy.symm.trans ((congrArg i eq).trans hx))
      exact mem_erase.mpr ⟨ne,mem_image.mpr ⟨y,mem_biUnion.mpr
        ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,mem_erase.mpr
          ⟨yx,mem_filter.mpr ⟨mem_univ _,e.symm⟩⟩⟩,hy⟩⟩
  have sym a d (e : a ∈ G d) : d ∈ G a := by
    obtain ⟨ne,x,y,hx,hy,eq⟩ := (mem _ _).mp e
    exact (mem _ _).mpr ⟨ne.symm,y,x,hy,hx,eq.symm⟩
  have sm a : (G a).card < 2^t := by
    have st x : (T x).card ≤ b - 1 := by
      unfold T
      rw [card_erase_of_mem (by simp)]
      exact Nat.sub_le_sub_right (cap _) _
    have bnd : ((S a).biUnion T).card ≤ h * (b-1) := by
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (b-1) (fun x _ => st x)).trans ?_)
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (siz a)
    exact lt_of_le_of_lt ((card_le_card (erase_subset _ _)).trans
      (card_image_le.trans bnd)) room
  obtain ⟨c,hc⟩ := greedy_binary G sym sm univ
  refine ⟨c,fun x y eq col => ?_⟩
  by_contra ne
  exact hc _ (mem_univ _) _ (mem_univ _) ne
    ((mem _ _).mpr ⟨ne,y,x,rfl,rfl,eq.symm⟩) col

variable {P : Type} [PartialOrder P] [Fintype P] {A : Set P}
    (idx : A → I) {g : P → Cube r} {w : I → (P → Cube r) → ℝ} {L : ℝ}

omit [Fintype I] [PartialOrder P] in
theorem mass_demand (i : I) (f : P → Cube r) :
    ∑ v, demand idx i f v = ((univ.filter fun x => idx x = i).card : ℝ) := by
  unfold demand
  rw [← Nat.cast_sum]
  simp only [← filter_filter]
  rw [sum_card_fiberwise_eq_card_filter _ univ (fun x : A => f x.val)]
  simp

theorem round_prefix (hd : Decomposition idx h) (hf : Feasible idx g w L)
    (cap : L ≤ (2:ℝ)^b) :
    ∃ f : I → P → Cube r, (∀ i, Monotone (f i) ∧ ∀ z, z ∉ A → f i z = g z) ∧
      ∀ v, (univ.filter fun x : A => f (idx x) x.val = v).card ≤ 2^b + h := by
  have mass i (f : P → Cube r) : ∑ v, demand idx i f v ≤ (h:ℝ) := by
    rw [mass_demand]
    exact_mod_cast hd.small i
  obtain ⟨f,pos,bd⟩ := float (demand idx) (h:ℝ) (by positivity)
    (fun _ _ _ => Nat.cast_nonneg _) mass w hf.prob
  refine ⟨f,fun i => hf.valid i (f i) (pos i),fun v => ?_⟩
  have cnt := window_count idx f (fun _ => True) v
  simp only [if_true,and_true] at cnt
  have bound := bd v
  rw [cnt] at bound
  have om : 0 ≤ occupied A g v := Nat.cast_nonneg _
  have z := bound.trans (add_le_add_right
    ((le_add_of_nonneg_left om).trans ((hf.bound v).trans cap)) (h:ℝ))
  exact_mod_cast z

omit [Fintype I] in
theorem local_numbering (hd : Decomposition idx h) (hh : 1 ≤ h) :
    ∃ q : A → ℕ, (∀ x, 1 ≤ q x ∧ q x ≤ h) ∧
      (∀ x y, idx x = idx y → q x = q y → x = y) ∧
      (∀ x y, idx x = idx y → x < y → q x < q y) := by
  have cap (a b : ℕ) (ab : a ≤ b) (bt : b ≤ 1) (i : I) :
      (univ.filter fun x => idx x = i ∧ a < 1 ∧ 1 ≤ b).card + a ≤ b + (h-1) := by
    by_cases e : a < 1 ∧ 1 ≤ b
    · simp only [e,and_true]
      have := hd.small i
      omega
    · simp only [e,and_false]
      simp
      omega
  obtain ⟨q,b,inj,lt⟩ := queue (T:=1) (D:=h-1) (fun _ => 1) idx
    (fun _ => ⟨Nat.zero_lt_one,le_rfl⟩) cap
  exact ⟨q, fun x => ⟨(b x).1,by have := (b x).2; omega⟩,inj,fun x y e => lt x y e rfl⟩


/-- The colour occupies t coordinates and each block gets a chain in h+1 further
coordinates. Skeleton elements have either empty or full suffix. -/
theorem pack_colour (hd : Decomposition idx h) (hh : 1 ≤ h)
    (hf : Feasible idx g w L) (cap : L ≤ (2:ℝ)^b)
    (room : h*(2^b+h-1) < 2^t) :
    Admits P (r+(t+(h+1))) := by
  obtain ⟨f,hf',bd⟩ := round_prefix idx hd hf cap
  let v (x : A) := f (idx x) x.val
  obtain ⟨c,colour⟩ := conflict_colour idx v hd.small bd room
  obtain ⟨q,bq,iq,ltq⟩ := local_numbering idx hd hh
  let seg (k : ℕ) : Cube (h+1) := univ.filter fun j => j.val < k
  have mem (k) (j : Fin (h+1)) : j ∈ seg k ↔ j.val < k := by simp [seg]
  have order (x y : A) (inc : seg (q x) ⊆ seg (q y)) : q x ≤ q y := by
    by_contra! l
    let j : Fin (h+1) := ⟨q y,Nat.lt_succ_of_le (bq y).2⟩
    exact lt_irrefl _ ((mem _ j).mp (inc ((mem _ j).mpr l)))
  let e : Fin t ⊕ Fin (h+1) ≃ Fin (t+(h+1)) := Fintype.equivOfCardEq (by simp)
  let z (x : A) := (BooleanExtensions.split e).symm (c (idx x),seg (q x))
  have view (x : A) : BooleanExtensions.split e (z x) = (c (idx x),seg (q x)) :=
    Equiv.apply_symm_apply _ _
  refine glue idx hd hf.key f hf' z ?_ ?_ ?_
  · intro x
    have hq : (BooleanExtensions.split e (z x)).2 = seg (q x) := congrArg Prod.snd (view x)
    constructor
    · intro empty
      have u : (⟨0,by omega⟩ : Fin (h+1)) ∈ seg (q x) := (mem _ _).mpr (bq x).1
      rw [← hq,empty] at u
      exact not_mem_empty _ ((take_mem _ _ _).mp u)
    · intro full
      let j : Fin (h+1) := ⟨h,by omega⟩
      have u : j ∈ (BooleanExtensions.split e (z x)).2 := by
        rw [full]
        exact (take_mem _ _ _).mpr (mem_univ _)
      rw [hq,mem] at u
      exact (not_lt_of_ge (bq x).2) u
  · intro x y le
    rw [show z x ≤ z y ↔ z x ⊆ z y from Iff.rfl,split_le e,view,view,hd.component x y le]
    refine ⟨Subset.rfl,?_⟩
    have a : q x ≤ q y := by
      rcases le.eq_or_lt with e|l
      · exact le_of_eq (congrArg q e)
      exact (ltq x y (hd.component x y le) l).le
    intro j hj
    exact (mem _ _).mpr (lt_of_lt_of_le ((mem _ _).mp hj) a)
  · intro x y xy zz
    have a := congrArg (BooleanExtensions.split e) zz
    rw [view,view,Prod.mk.injEq] at a
    exact iq _ _ (colour _ _ xy a.1) (le_antisymm (order _ _ a.2.le) (order _ _ a.2.ge))

theorem dim_colour (hd : Decomposition idx h) (hh : 1 ≤ h)
    (opt : OptAt idx r) (cap : Lambda idx ≤ (2:ℝ)^(r+b)) :
    dim P ≤ r + (Nat.clog 2 (h * (2^b+h)) + (h+1)) := by
  obtain ⟨g,w,L,hf,hL⟩ := opt_load idx opt cap
  have lt : h * (2^b+h-1) < h * (2^b+h) :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.add_pos_right _ hh) Nat.zero_lt_one) hh
  exact dim_le (pack_colour idx hd hh hf hL (lt.trans_le (Nat.le_pow_clog (by decide) _)))

/-- Version with an explicit logarithmic error in integer units. -/
theorem dim_colour_simple (hd : Decomposition idx h) (hh : 1 ≤ h)
    (opt : OptAt idx r) (cap : Lambda idx ≤ (2:ℝ)^(r+b)) :
    dim P ≤ r + b + h + 2 * Nat.clog 2 h + 2 := by
  have l := dim_colour idx hd hh opt cap
  have hh' := Nat.le_pow_clog (by decide : 1 < 2) h
  let u := Nat.clog 2 h
  have lt : Nat.clog 2 (h*(2^b+h)) ≤ b + 2*u + 1 := by
    rw [← Nat.le_pow_iff_clog_le (by decide : 1 < 2),pow_succ,pow_add,two_mul,pow_add]
    have a : 1 ≤ 2^b := Nat.one_le_pow b 2 (by decide)
    have hu : h ≤ 2^u := hh'
    have p : 2^b + h ≤ 2^b * 2^u * 2 := by
      have p₁ := Nat.mul_le_mul_left (2^b) (hh.trans hu)
      have p₂ := Nat.mul_le_mul_right (2^u) a
      nlinarith
    exact (Nat.mul_le_mul hu p).trans (by apply le_of_eq; ring)
  unfold u at lt
  omega

theorem one_exact (hd : Decomposition idx 1) (opt : OptAt idx r)
    (cap : Lambda idx ≤ (2:ℝ)^(r+b)) : dim P ≤ r+b := by
  obtain ⟨g,w,L,hf,hL⟩ := opt_load idx opt cap
  exact dim_le (singleton_pack idx hd hf hL)

end Blocks

