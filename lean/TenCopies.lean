import TenDouble
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Boxes
set_option maxHeartbeats 1400000
variable {l u b n M : ℕ}

theorem embeds (p : Two l u b M) (ul : u < l) : Admits (Q M b) (2*l) := by
  let f : Q M b → Cube (2*l)
    | ⟨i,false,j⟩ => p.bot i j
    | ⟨i,true,j⟩ => (p.top i j)ᶜ
  have no (i j k a) : p.bot i j ≠ (p.top k a)ᶜ := by
    intro eq
    have := congrArg Finset.card eq
    rw [p.small,card_compl,Fintype.card_fin,p.other] at this
    omega
  refine ⟨f,?_,?_⟩
  · rintro ⟨i,_|_,j⟩ ⟨k,_|_,a⟩ e
    · have q := p.inj (a₁:=(i,j)) (a₂:=(k,a)) e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
      rfl
    · exact (no i j k a e).elim
    · exact (no k a i j e.symm).elim
    · have q := p.uniq (a₁:=(i,j)) (a₂:=(k,a)) (compl_injective e)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
      rfl
  · rintro ⟨i,s,j⟩ ⟨k,t,a⟩ ⟨eq,e|⟨x,y⟩⟩
    · rw [e]
    · change i=k at eq
      change s=false at x
      change t=true at y
      subst k s t
      exact p.cross _ _ _

def possible (n b : ℕ) := {M | Admits (Q M b) n}
def maxCopies (n b : ℕ) := sSup (possible n b)

theorem zero_possible (n b) : 0 ∈ possible n b :=
  ⟨fun _ => ∅,fun {x} => Fin.elim0 x.block,fun {_ _} _ => Subset.rfl⟩

theorem bounded (pb : 1 ≤ b) (n) : BddAbove (possible n b) := by
  refine ⟨2^n,?_⟩
  rintro M ⟨f,hf⟩
  have z := Fintype.card_le_of_injective f hf.1
  rw [card_Q,Fintype.card_finset,Fintype.card_fin] at z
  exact (le_mul_of_one_le_left (Nat.zero_le M) (by omega : 1 ≤ 2*b)).trans z

theorem max_real (pb : 1 ≤ b) (n) : Admits (Q (maxCopies n b) b) n :=
  Nat.sSup_mem ⟨_,zero_possible n b⟩ (bounded pb n)

theorem lower_copies (pb : 1 ≤ b) (hu : 0 < u) (le : u ≤ l) (room : 2*b ≤ l.choose u) :
    (2*l).choose (l-u) / (4*b) ≤ maxCopies (2*l) b := by
  obtain ⟨p⟩ := place (Nat.sub_le l u) (by rwa [Nat.choose_symm le]) pb
    (Nat.div_mul_le_self ((2*l).choose (l-u)) (4*b))
  exact le_csSup (bounded pb _) (embeds p (by omega))

def tail (n k : ℕ) := ∑ j ∈ range k, n.choose j

theorem few (C : Cube (2*l)) (small : C.card ≤ l) (f : Fin b → Cube (2*l))
    (inj : Function.Injective f) (sub : ∀ j, f j ⊆ C) :
    b - tail l (u+1) ≤ (univ.filter fun j => (f j).card < l-u).card := by
  let T := C.powerset.filter fun X => X.card ∈ range (u+1)
  have ct : T.card ≤ tail l (u+1) := by
    unfold T tail
    rw [← sum_card_fiberwise_eq_card_filter _ _ Finset.card]
    apply sum_le_sum
    intro j _
    have e : (C.powerset.filter fun X => X.card=j) = C.powersetCard j := by
      ext X; simp
    rw [e,card_powersetCard]
    exact Nat.choose_le_choose j small
  have inc : (univ.filter fun j => ¬(f j).card < l-u).image (fun j => C \ f j) ⊆ T := by
    intro X hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have z := card_sdiff_add_card_eq_card (sub j)
    have := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,mem_range.mpr (by omega)⟩
  have ii : Function.Injective (fun j => C \ f j) := by
    intro i j eq
    apply inj
    have w (x) : C \ (C \ f x) = f x := by
      ext y
      have t : y ∈ f x → y ∈ C := fun e => sub x e
      simp only [mem_sdiff];tauto
    exact (w i).symm.trans ((congrArg (fun s => C \ s) eq).trans (w j))
  have z := (card_le_card inc).trans ct
  rw [card_image_of_injective _ ii] at z
  have sum := filter_card_add_filter_neg_card_eq_card (s:=univ) (fun j => (f j).card < l-u)
  rw [card_univ,Fintype.card_fin] at sum
  omega

theorem single_cut {f : Q M b → Cube (2*l)} (hf : Weak f) (i : Fin M) (u : ℕ) :
    ∃ s : Bool, b - tail l (u+1) ≤ (univ.filter fun j =>
      (if s then (f ⟨i,s,j⟩)ᶜ else f ⟨i,s,j⟩).card < l-u).card := by
  let C := univ.biUnion fun j => f ⟨i,false,j⟩
  by_cases h : C.card ≤ l
  · refine ⟨false,few C h (fun j => f ⟨i,false,j⟩)
      (fun _ _ e => by simpa using hf.1 e) ?_⟩
    exact fun j => subset_biUnion_of_mem (fun k => f ⟨i,false,k⟩) (mem_univ j)
  · have a : Cᶜ.card ≤ l := by rw [card_compl,Fintype.card_fin];omega
    refine ⟨true,few _ a (fun j => (f ⟨i,true,j⟩)ᶜ)
      (fun _ _ e => by simpa using hf.1 (compl_injective e)) ?_⟩
    intro j
    apply compl_subset_compl.mpr
    exact biUnion_subset.mpr fun j' _ => hf.2 (x:=⟨i,false,j'⟩)
      (y:=⟨i,true,j⟩) ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩

theorem upper_copies (pb : 1 ≤ b) (l u : ℕ) :
    maxCopies (2*l) b * (b - tail l (u+1)) ≤ 2*tail (2*l) (l-u) := by
  let M := maxCopies (2*l) b
  obtain ⟨f,hf⟩ := max_real pb (2*l)
  choose s bd using fun i => single_cut hf i u
  let g (x : Fin M × Fin b) : Bool × Cube (2*l) :=
    (s x.1,if s x.1 then (f ⟨x.1,s x.1,x.2⟩)ᶜ else f ⟨x.1,s x.1,x.2⟩)
  have inj : Function.Injective g := by
    rintro ⟨i,j⟩ ⟨k,w⟩ e
    obtain ⟨a,c⟩ := Prod.mk.inj e
    change s i = s k at a
    have eq : f ⟨i,s i,j⟩ = f ⟨k,s k,w⟩ := by
      cases u1 : s i <;> simp only [← a,u1,Bool.false_eq_true,ite_false,if_true] at c
      · simpa [← a,u1] using c
      · have := compl_injective c
        simpa [← a,u1] using this
    simpa using congrArg (fun x => (x.block,x.pt.2)) (hf.1 eq)
  let T := univ.filter fun X : Cube (2*l) => X.card ∈ range (l-u)
  have ct : T.card = tail (2*l) (l-u) := by
    unfold T tail
    rw [← sum_card_fiberwise_eq_card_filter _ _ Finset.card]
    apply sum_congr rfl
    intro j _
    have : univ.filter (fun X : Cube (2*l) => X.card=j) = level (2*l) j := by ext; simp
    rw [this,size_level]
  let U := univ.filter fun x => (g x).2.card < l-u
  have inc : U.image g ⊆ (univ : Finset Bool) ×ˢ T := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,mem_range.mpr (mem_filter.mp hx).2⟩⟩
  have z := card_le_card inc
  rw [card_image_of_injective _ inj,card_product,card_univ,Fintype.card_bool,ct] at z
  have q := sum_le_sum (s:=univ) (fun i _ => bd i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at q
  apply le_trans _ z
  simp only [U,g,card_filter,Fintype.sum_prod_type]
  simpa only [card_filter] using q

end Boxes
