import LongMaximum
import TenMix

/-! The obstruction persists when all small skeletons are allowed.
Selected rows carry a standard embedding. A single independent suffix
is used for each of the two halves of every remaining row. -/
namespace LongChains
open Finset BooleanExtensions Blocks
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {M a N k : ℕ} {K : Finset (Fin M)}

def touched : Original k M → Finset (Fin M)
  | .row i => {i.1}
  | _ => ∅

def Kept (K : Finset (Fin M)) (x : Original k M) := touched x ⊆ K

theorem select_rows (S : Finset (Original k M)) (sa : S.card ≤ a) (am : a ≤ M) :
    ∃ K : Finset (Fin M), K.card = a ∧ ∀ x ∈ S, Kept K x := by
  have le : (S.biUnion touched).card ≤ a := by
    apply le_trans (card_biUnion_le_card_mul S touched 1 (by
      intro x _
      cases x <;> simp [touched]))
    simpa
  obtain ⟨K,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ _) le (by simpa)
  exact ⟨K,size,fun x hx _ h => sub (mem_biUnion.mpr ⟨x,hx,h⟩)⟩

variable (e : K ≃ Fin a) (R : Rows N k a)

def compress : (x : Original k M) → Kept K x → Original k a
  | .p,_ => .p
  | .q,_ => .q
  | .u,_ => .u
  | .v,_ => .v
  | .row i,h => .row (e ⟨i.1,h (mem_singleton_self _)⟩,i.2)
  | .stem i,_ | .dot i,_ => Fin.elim0 i

theorem compress_injective {x y : Original k M} (hx : Kept K x) (hy : Kept K y)
    (eq : compress e x hx = compress e y hy) : x = y := by
  cases x <;> cases y <;> simp [compress] at eq ⊢ <;>
    first | exact Fin.elim0 (by assumption) | exact Prod.ext eq.1 eq.2

def padded (X : Cube N) : Rows N k M where
  z i j := if hi : i ∈ K then R.z (e ⟨i,hi⟩) j else X
  mono i := by
    intro j z h
    split
    · exact R.mono _ h
    · exact le_rfl

theorem pinned (X : Cube N) (x : Original k M) (hx : Kept K x) :
    (padded e R X).label x = R.label (compress e x hx) := by
  cases x with
  | stem i | dot i => exact Fin.elim0 i
  | row i =>
    have h : i.1 ∈ K := hx (mem_singleton_self _)
    simp [Rows.label,Rows.raw,compress,padded,h]
  | _ => rfl

theorem among_kept (hr : Function.Injective R.label) (X : Cube N) {x y : Original k M}
    (hx : Kept K x) (hy : Kept K y) (eq : (padded e R X).label x = (padded e R X).label y) :
    x = y := by
  rw [pinned _ _ _ _ hx,pinned _ _ _ _ hy] at eq
  exact compress_injective e hx hy (hr eq)

def entry (b : Bool) (p : Fin M × Fin k) : Original k M :=
  .row (p.1,⟨if b then k+p.2.val else p.2.val,by split <;> omega⟩)

theorem outside_column (X V : Cube N) (b : Bool) (x : Original k M)
    (out : ¬ Kept K x) (eq : (padded e R X).label x = FourChains.withBit (b,V)) :
    X = V ∧ x ∈ (Kᶜ ×ˢ univ).image (entry b) := by
  cases x <;> simp [Kept,touched] at out
  rename_i i
  have q := FourChains.bit_injective eq
  simp [Rows.raw,padded,out] at q
  refine ⟨q.2,?_⟩
  rw [←q.1]
  by_cases l : k ≤ i.2.val
  · refine mem_image.mpr ⟨(i.1,⟨i.2.val-k,by omega⟩),
      mem_product.mpr ⟨mem_compl.mpr out,mem_univ _⟩,?_⟩
    simp [entry,flag,l]
  · refine mem_image.mpr ⟨(i.1,⟨i.2.val,by omega⟩),
      mem_product.mpr ⟨mem_compl.mpr out,mem_univ _⟩,?_⟩
    simp [entry,flag,l]

theorem column_count (hr : Function.Injective R.label) (size : K.card = a)
    (X V : Cube N) (b : Bool) :
    countAll (padded e R X).label (FourChains.withBit (b,V)) ≤
      1 + if X=V then ((M-a:ℕ):ℝ) * k else 0 := by
  let T := univ.filter fun x => (padded e R X).label x = FourChains.withBit (b,V)
  let S := T.filter (Kept K)
  let L := T.filter (fun x => ¬Kept K x)
  have one : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,h⟩ := mem_filter.mp hx
    obtain ⟨c,t⟩ := mem_filter.mp hy
    exact among_kept e R hr X h t ((mem_filter.mp a).2.trans (mem_filter.mp c).2.symm)
  have add : S.card + L.card = T.card := filter_card_add_filter_neg_card_eq_card (Kept K)
  change (T.card:ℝ) ≤ _
  rw [← add,Nat.cast_add]
  refine add_le_add (by exact_mod_cast one) ?_
  have ex (x) (hx : x ∈ L) := outside_column e R X V b x
    (mem_filter.mp hx).2 (mem_filter.mp (mem_filter.mp hx).1).2
  split
  · have sub : L ⊆ (Kᶜ ×ˢ univ).image (entry b) := fun x hx => (ex x hx).2
    have c := (card_le_card sub).trans card_image_le
    rw [card_product,card_compl,size,card_univ,Fintype.card_fin,Fintype.card_fin] at c
    exact_mod_cast c
  · rename_i h
    have emp : L = ∅ := not_nonempty_iff_eq_empty.mp fun ⟨x,hx⟩ => h (ex x hx).1
    simp [emp]

theorem all_columns (hr : Function.Injective R.label) (size : K.card = a)
    (v : Cube (N+1)) :
    ∑ X : Cube N, (1/(2:ℝ)^N) * countAll (padded e R X).label v ≤
      1 + ((M-a:ℕ):ℝ)*k/2^N := by
  have bij : Function.Bijective (FourChains.withBit (N:=N)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨FourChains.bit_injective,by simp [FourChains.Suffix,pow_succ,mul_comm]⟩
  obtain ⟨⟨b,V⟩,rfl⟩ := bij.2 v
  have c := sum_le_sum (s:=univ) fun X _ => column_count e R hr size X V b
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_finset,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,mul_one,sum_ite_eq',if_pos (mem_univ _)] at c
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left c (by positivity))
  exact le_of_eq (by field_simp)

variable {I : Type} [Fintype I] {A : Set (Original k M)} (idx : A → I)

theorem padded_cost (sa : (skeleton A).card ≤ a) (am : a ≤ M) (std : Standard N k a) :
    Lambda idx ≤ 2^(N+1) + 2*k*((M:ℝ)-a) := by
  obtain ⟨R,hr⟩ := std
  obtain ⟨K,size,kept⟩ := select_rows _ sa am
  let e : K ≃ Fin a := Fintype.equivFinOfCardEq (by simp [size])
  let F := fun X => (padded e R X).label
  have mono X : Monotone (F X) := Rows.label_mono _
  have fix (x : Original k M) (hx : x ∉ A) : Kept K x := kept x ((mem_sk _ _).mpr hx)
  have key : OnSkeleton A (F ∅) :=
    ⟨fun _ _ hx hy h => among_kept e R hr _ (fix _ hx) (fix _ hy) h,
      fun _ _ _ _ h => mono _ h⟩
  have same (X : Cube N) (x : Original k M) (hx : x ∉ A) : F X x = F ∅ x :=
    (pinned e R X x (fix x hx)).trans (pinned e R ∅ x (fix x hx)).symm
  have prob : ∑ _ : Cube N, (1/(2:ℝ)^N) = 1 := by
    simp [Cube]
  have c := mixture_bound idx _ key _ (fun _ => by positivity) prob F mono same
    (all_columns e R hr size)
  apply c.trans
  rw [Nat.cast_sub am,pow_succ]
  exact le_of_eq (by field_simp; ring)

/-- Inequality (9) for every skeleton and every partition of its complement. -/
theorem alternate_skeleton (hn : 0 < N) (small : (skeleton A).card ≤ standardMax N k)
    (fit : standardMax N k ≤ M) :
    0 ≤ Lambda idx - (2*(k:ℝ)*M+4) ∧
    Lambda idx - (2*(k:ℝ)*M+4) ≤ 2^(N+1) - 2*k*standardMax N k - 4 := by
  have lo := (sandwich idx).1
  rw [card_V] at lo
  push_cast at lo
  have hi := padded_cost idx small fit (standard_spec hn k)
  constructor <;> linarith

#print axioms alternate_skeleton
end
end LongChains
