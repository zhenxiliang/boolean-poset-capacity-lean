import OrdCorollaries

/-!
# The three-slot reduction from CLIQUE to binomial rank feasibility

Graph edges are indexed distinct two-element sets. Every large rank
has a fixed block containing an anchor. A point may only move in its
specified interval. We order disjoint intervals directly and also order
each vertex below every incident edge.
-/
namespace OrdRanks.Clique
open Finset BooleanExtensions
open scoped Classical
noncomputable section

structure Instance where
  v : ℕ
  w : ℕ
  k : ℕ
  edge : Fin w ↪ Finset (Fin v)
  pair : ∀ e, (edge e).card = 2
  minK : 2 ≤ k
  maxK : k ≤ v
  enough : k.choose 2 ≤ w

namespace Instance
variable (G : Instance)

def Yes := ∃ S : Finset (Fin G.v), S.card = G.k ∧
    ∀ X ⊆ S, X.card = 2 → ∃ e, G.edge e = X

def p := bits (G.v+G.w+2)
def m := 2*G.p+4
def A : Fin (G.m+1) := ⟨G.p+1,by unfold m; omega⟩
def B : Fin (G.m+1) := ⟨G.p+2,by unfold m; omega⟩
def C : Fin (G.m+1) := ⟨G.p+3,by unfold m; omega⟩
def b := G.k.choose 2

theorem AB : G.A < G.B := Nat.lt_succ_self _
theorem BC : G.B < G.C := Nat.lt_succ_self _
theorem AC : G.A < G.C := G.AB.trans G.BC

theorem central (n : ℕ) : 2^n ≤ (2*n).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega,Nat.choose_succ_succ',
      ← Nat.choose_symm (show n+1 ≤ 2*n+1 by omega),show 2*n+1-(n+1) = n by omega,pow_succ]
    have h : 2^n ≤ (2*n+1).choose n := ih.trans (Nat.choose_le_succ _ _)
    omega

theorem largeA : G.v+G.w < bin G.m G.A := by
  have s : G.v+G.w+2 ≤ 2^G.p := Nat.le_pow_clog (by decide) _
  have le := (central (G.p+1)).trans (Nat.choose_le_choose _ (show
    2*(G.p+1) ≤ G.m by unfold m; omega))
  rw [pow_succ] at le
  change _ < G.m.choose (G.p+1)
  omega

theorem largeB : G.v+G.w < bin G.m G.B :=
  G.largeA.trans_le (Nat.choose_le_succ_of_lt_half_left (by unfold A m; dsimp; omega))

theorem largeC : G.v+G.w < bin G.m G.C := by
  change _ < G.m.choose (G.p+3)
  rw [← Nat.choose_symm (show G.p+3 ≤ G.m by unfold m; omega),
    show G.m-(G.p+3) = G.p+1 by unfold m; omega]
  exact G.largeA

def reserve (i : Fin (G.m+1)) :=
  (if i = G.A then G.k else 0) + (if i = G.B then G.v-G.k+G.b else 0) +
    (if i = G.C then G.w-G.b else 0)

theorem reserve_sum : ∑ i, G.reserve i = G.v+G.w := by
  simp [reserve,sum_add_distrib,b]
  have := G.maxK
  have := G.enough
  omega

theorem reserve_lt (i : Fin (G.m+1)) : G.reserve i < bin G.m i := by
  have le : G.reserve i ≤ G.v + G.w := by
    rw [← G.reserve_sum]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  by_cases a : i = G.A
  · exact le.trans_lt (a.symm ▸ G.largeA)
  by_cases b : i = G.B
  · exact le.trans_lt (b.symm ▸ G.largeB)
  by_cases c : i = G.C
  · exact le.trans_lt (c.symm ▸ G.largeC)
  simp [reserve,a,b,c,bin_pos]

def fixed (i : Fin (G.m+1)) := bin G.m i - G.reserve i

theorem fixed_pos (i : Fin (G.m+1)) : 0 < G.fixed i := Nat.sub_pos_of_lt (G.reserve_lt i)
theorem fixed_add (i : Fin (G.m+1)) : G.fixed i + G.reserve i = bin G.m i :=
  Nat.sub_add_cancel (G.reserve_lt i).le

inductive Point (G : Instance)
| anchor (x : K G.fixed)
| vertex (v : Fin G.v)
| edge (e : Fin G.w)

namespace Point
def equiv (G : Instance) : Point G ≃ (K G.fixed ⊕ Fin G.v ⊕ Fin G.w) where
  toFun
    | anchor x => .inl x
    | vertex v => .inr (.inl v)
    | edge e => .inr (.inr e)
  invFun
    | .inl x => anchor x
    | .inr (.inl v) => vertex v
    | .inr (.inr e) => edge e
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _|(_|_) <;> rfl

instance : Fintype (Point G) := Fintype.ofEquiv _ (equiv G).symm

theorem size : Fintype.card (Point G) = 2^G.m := by
  rw [Fintype.card_congr (equiv G),Fintype.card_sum,Fintype.card_sum,card_K,
    Fintype.card_fin,Fintype.card_fin,← G.reserve_sum,← sum_add_distrib,← bin_sum]
  exact sum_congr rfl (fun i _ => G.fixed_add i)

theorem polynomial : Fintype.card (Point G) ≤ 64 * (G.v+G.w+2)^2 := by
  have v : 1 < G.v+G.w+2 := by omega
  have l : 0 < G.p := Nat.clog_pos (by decide) v
  have b : 2^(G.p-1) < G.v+G.w+2 := Nat.pow_pred_clog_lt_self (by decide) v
  rw [size,m,show 2*G.p+4 = 6 + (G.p-1)*2 by omega,pow_add,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b.le _)

variable {G : Instance}

def lo : Point G → Fin (G.m+1)
  | anchor x => x.level
  | vertex _ => G.A
  | edge _ => G.B

def hi : Point G → Fin (G.m+1)
  | anchor x => x.level
  | vertex _ => G.B
  | edge _ => G.C

def Inc : Point G → Point G → Prop
  | vertex v, edge e => v ∈ G.edge e
  | _, _ => False

def less (x y : Point G) := hi x < lo y ∨ Inc x y

theorem bounds (x : Point G) : lo x ≤ hi x := by
  cases x
  · exact le_rfl
  · exact G.AB.le
  exact G.BC.le

theorem inc_bounds {x y : Point G} (e : Inc x y) :
    hi x ≤ lo y ∧ lo x < lo y ∧ hi x < hi y := by
  cases x <;> cases y <;> simp only [Inc] at e
  exact ⟨le_rfl,G.AB,G.BC⟩

theorem inc_lt {x y : Point G} (l : less x y) : lo x < lo y ∧ hi x < hi y := by
  rcases l with l|l
  · exact ⟨(bounds x).trans_lt l,l.trans_le (bounds y)⟩
  exact (inc_bounds l).2

instance : PartialOrder (Point G) where
  le x y := x = y ∨ less x y
  le_refl x := .inl rfl
  le_trans x y z l r := by
    rcases l with rfl|l
    · exact r
    rcases r with rfl|r
    · exact .inr l
    refine .inr (.inl ?_)
    rcases l with l|l
    · exact l.trans (inc_lt r).1
    exact (inc_bounds l).1.trans_lt (inc_lt r).1
  le_antisymm x y l r := by
    rcases l with l|l
    · exact l
    rcases r with r|r
    · exact r.symm
    exact ((inc_lt l).1.trans (inc_lt r).1).false.elim

theorem lt_iff {x y : Point G} : x < y ↔ less x y := by
  constructor
  · exact fun l => (show x = y ∨ less x y from l.le).resolve_left l.ne
  exact fun l => lt_of_le_of_ne (Or.inr l) (fun e => (inc_lt l).1.ne (congrArg lo e))

def z (G : Instance) (i : Fin (G.m+1)) : Point G := anchor ⟨i,⟨0,G.fixed_pos i⟩⟩

theorem chain (G : Instance) : StrictMono (z G) := fun _ _ l => lt_iff.mpr (.inl l)
theorem height (G : Instance) : Height (Point G) (G.m+1) := by
  have h : StrictMono (@lo G) := fun _ _ l => (inc_lt (lt_iff.mp l)).1
  exact ⟨⟨z G,chain G⟩,fun c => by have := chain_le h c; omega⟩

theorem forced {f : Point G → Fin (G.m+1)} (h : StrictMono f) (x : Point G) :
    lo x ≤ f x ∧ f x ≤ hi x := by
  have s : StrictMono (f ∘ z G) := h.comp (chain G)
  have e : f (z G (f x)) = f x := le_antisymm (s.le_id (f x)) (s.id_le (f x))
  constructor
  · by_contra! l
    exact (h (lt_iff.mpr (.inl (show hi (z G (f x)) < lo x from l)))).ne e
  by_contra! l
  exact (h (lt_iff.mpr (.inl (show hi x < lo (z G (f x)) from l)))).ne e.symm

end Point
end Instance
end
end OrdRanks.Clique
