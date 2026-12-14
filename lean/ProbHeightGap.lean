import ProbHeightWide

/-! A set of w distinct labels within a Boolean interval consumes at least
ceil(log₂ w) coordinates. Apply this successively to the interior levels. -/
namespace WideLayers
open BooleanExtensions Finset
open scoped Classical
noncomputable section
variable {n t w M : ℕ}

def gap (t w : ℕ) := (t-1)*Nat.clog 2 w

theorem interval_bits (F : Fin w → Cube n) (fi : Function.Injective F)
    (A B : Cube n) (ab : A ⊆ B) (inc : ∀ i, A ⊆ F i ∧ F i ⊆ B) :
    A.card + Nat.clog 2 w ≤ B.card := by
  have h : univ.image F ⊆ OrdRanks.window A B := by
    intro X hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,inc i⟩
  have k := card_le_card h
  rw [card_image_of_injective _ fi,card_univ,Fintype.card_fin,OrdRanks.card_window ab] at k
  have := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp k
  have := card_le_card ab
  omega

theorem accumulated (F : Fin (2*t) → Fin w → Cube n)
    (fi : ∀ j, Function.Injective (F j))
    (mo : ∀ j k, j < k → ∀ a b, F j a ⊆ F k b)
    (i j : Fin (2*t)) (eq : i.val+t = j.val) (a b : Fin w) :
    (F i a).card + gap t w ≤ (F j b).card := by
  have grow (l : ℕ) (hl : l < t) :
      ∃ S : Cube n, (F i a).card + l*Nat.clog 2 w ≤ S.card ∧
        ∀ k : Fin (2*t), i.val+l < k.val → ∀ c, S ⊆ F k c := by
    induction l with
    | zero =>
      exact ⟨F i a,by simp,fun k hk c => mo i k hk a c⟩
    | succ l ih =>
      obtain ⟨S,hS,inc⟩ := ih (by omega)
      let k : Fin (2*t) := ⟨i.val+(l+1),by omega⟩
      let T := univ.biUnion (F k)
      have sub (c : Fin w) : F k c ⊆ T :=
        fun _ hx => mem_biUnion.mpr ⟨c,mem_univ _,hx⟩
      have low (c) := inc k (by unfold k;dsimp;omega) c
      have d := interval_bits _ (fi k) S T ((low a).trans (sub a)) fun c => ⟨low c,sub c⟩
      refine ⟨T,?_,?_⟩
      · rw [Nat.succ_mul];omega
      · intro q hq c x hx
        obtain ⟨e,_,he⟩ := mem_biUnion.mp hx
        exact mo k q (show k.val < q.val by unfold k;dsimp;omega) e c he
  obtain ⟨S,hS,h⟩ := grow (t-1) (by omega)
  exact hS.trans (card_le_card (h j (by omega) b))

def slot (j : Fin (2*t)) (a : Fin w) : Fin (2*(t*w)) :=
  ⟨j.val*w + a.val,by
    have e := Nat.mul_le_mul_right w j.isLt
    rw [Nat.succ_mul, mul_assoc 2] at e
    omega⟩

theorem slot_div (j : Fin (2*t)) (a : Fin w) : (slot j a).val / w = j.val := by
  apply Nat.div_eq_of_lt_le
  · exact Nat.le_add_right _ _
  · rw [Nat.succ_mul j.val]
    exact Nat.add_lt_add_left a.isLt _

theorem slot_lt {j k : Fin (2*t)} (h : j < k) (a b : Fin w) : slot j a < slot k b := by
  have e := Nat.mul_le_mul_right w (show j.val+1 ≤ k.val from h)
  rw [Nat.succ_mul] at e
  change j.val*w+a.val < k.val*w+b.val
  omega

def point (i : Fin M) (j : Fin (2*t)) (a : Fin w) : Wide t w M :=
  LongChains.V.row (i,slot j a)

theorem point_eq {i i' : Fin M} {j j' : Fin (2*t)} {a a' : Fin w}
    (e : point i j a = point i' j' a') : i = i' ∧ j = j' ∧ a = a' := by
  obtain ⟨h,b⟩ := Prod.mk.inj (LongChains.V.row.inj (congrArg old e))
  have zj : j = j' := by
    apply Fin.ext
    rw [←slot_div j a,b,slot_div]
  subst j'
  exact ⟨h,rfl,Fin.ext (Nat.add_left_cancel (congrArg Fin.val b))⟩

theorem point_lt (i : Fin M) (j k : Fin (2*t)) (h : j < k) (a b : Fin w) :
    point i j a < point i k b := by
  apply lt_of_le_of_ne _ (fun e => h.ne (point_eq e).2.1)
  refine ⟨⟨rfl,(slot_lt h a b).le⟩,fun _ _ => Or.inr ?_⟩
  change (slot j a).val / w < (slot k b).val / w
  rw [slot_div,slot_div]
  exact h

abbrev Pair (t w M : ℕ) := Fin M × Fin t × Fin w
def left (j : Fin t) : Fin (2*t) := ⟨j.val,by omega⟩
def right (j : Fin t) : Fin (2*t) := ⟨t+j.val,by omega⟩
def X (e : Pair t w M) := point e.1 (left e.2.1) e.2.2
def Y (e : Pair t w M) := point e.1 (right e.2.1) e.2.2

theorem X_inj : Function.Injective (X (t:=t) (w:=w) (M:=M)) := by
  intro a b e
  obtain ⟨i,j,k⟩ := point_eq e
  exact Prod.ext i (Prod.ext (Fin.ext (congrArg (@Fin.val (2*t)) j)) k)

theorem Y_inj : Function.Injective (Y (t:=t) (w:=w) (M:=M)) := by
  intro a b e
  obtain ⟨i,j,k⟩ := point_eq e
  exact Prod.ext i (Prod.ext (Fin.ext (Nat.add_left_cancel (congrArg Fin.val j))) k)

theorem XY_ne (a b : Pair t w M) : X a ≠ Y b := by
  intro e
  have q := congrArg Fin.val (point_eq e).2.1
  change a.2.1.val = t + b.2.1.val at q
  omega

def p (t w M : ℕ) : Wide t w M := LongChains.V.p
def q (t w M : ℕ) : Wide t w M := LongChains.V.q
def r (t w M : ℕ) : Wide t w M := LongChains.V.u
def s (t w M : ℕ) : Wide t w M := LongChains.V.v

theorem pq : p t w M < q t w M :=
  lt_of_le_of_ne ⟨trivial,fun h => False.elim h⟩ (fun e => by cases congrArg old e)
theorem rs : r t w M < s t w M :=
  lt_of_le_of_ne ⟨trivial,fun h => False.elim h⟩ (fun e => by cases congrArg old e)

theorem lower (i : Fin M) (j : Fin (2*t)) (a : Fin w) (l : j.val < t) :
    point i j a ≤ p t w M := by
  have e := Nat.mul_le_mul_right w l
  rw [Nat.succ_mul] at e
  exact ⟨(show (slot j a).val < t*w by unfold slot;dsimp;omega),fun _ h => False.elim h⟩

theorem upper (i : Fin M) (j : Fin (2*t)) (a : Fin w) (l : t ≤ j.val) :
    s t w M ≤ point i j a :=
  ⟨(Nat.mul_le_mul_right w l).trans (Nat.le_add_right _ _),fun h => False.elim h⟩

end
end WideLayers
