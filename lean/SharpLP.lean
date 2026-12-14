import SharpMaximum
import BlocksLP

/-!
# The exact fractional cost of the family

The external vertices are partitioned by their component number. Two
global monotone prefix maps are used with equal weights. Each of them
puts one pair in each of two prefixes, complementary to the other map.
-/
namespace FourChains
open Finset Blocks BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {M : ℕ}

def outside (M : ℕ) : Set (V M)
  | .x _ | .y _ => True
  | _ => False

@[simp] theorem mem_outside (x : V M) : x ∈ outside M ↔
    (match x with | .x _ | .y _ => True | _ => False) := by cases x <;> rfl

def idx : outside M → Fin M
  | ⟨.x i,_⟩ | ⟨.y i,_⟩ => i.1
  | ⟨.p,h⟩ | ⟨.q,h⟩ | ⟨.r,h⟩ | ⟨.s,h⟩ => False.elim h

def entry (i : Fin M) (c j : Bool) : outside M :=
  if c then ⟨.y (i,j),trivial⟩ else ⟨.x (i,j),trivial⟩

@[simp] theorem idx_entry (i : Fin M) (c j : Bool) : idx (entry i c j) = i := by
  cases c <;> rfl

theorem external (x : outside M) : ∃ i c j, x = entry i c j := by
  rcases x with ⟨_|_|_|_|⟨i,j⟩|⟨i,j⟩,h⟩
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h
  · exact ⟨i,false,j,rfl⟩
  · exact ⟨i,true,j,rfl⟩

theorem skeleton_size (M : ℕ) : (skeleton (outside M)).card = 4 := by
  have e : skeleton (outside M) = {.p,.q,.r,.s} := by
    ext x
    cases x <;> simp
  rw [e]
  simp

theorem components (M : ℕ) : Decomposition (idx (M := M)) 4 := by
  constructor
  · intro i
    letI : DecidableEq (Fin M) := fun a b => Classical.propDecidable (a = b)
    let f := fun t : Bool × Bool => entry i t.1 t.2
    have h : (univ.filter fun x => idx x = i) ⊆ univ.image f := by
      intro x hx
      obtain ⟨j,c,b,rfl⟩ := external x
      have e := (mem_filter.mp hx).2
      rw [idx_entry] at e
      subst j
      exact mem_image.mpr ⟨(c,b),mem_univ _,rfl⟩
    simpa using (card_le_card h).trans card_image_le
  · intro x y h
    obtain ⟨i,c,b,rfl⟩ := external x
    obtain ⟨j,d,a,rfl⟩ := external y
    change precedes _ _ at h
    rw [idx_entry,idx_entry]
    cases c <;> cases d <;> simp [entry,precedes] at h <;> simp_all
  · intro x y z h k
    obtain ⟨i,c,b,rfl⟩ := external x
    obtain ⟨j,d,a,rfl⟩ := external y
    change precedes _ _ at h k
    cases c <;> cases d <;> cases z <;> simp [entry,precedes] at *

def bits : Bool → Bool → BooleanExtensions.Cube 2
  | false,false => ∅
  | false,true => {1}
  | true,false => {0}
  | true,true => univ

theorem bits_unique : ∀ b c d e, bits b c = bits d e → b = d ∧ c = e := by decide +kernel

def plan (b : Bool) : V M → BooleanExtensions.Cube 2
  | .p => bits true false
  | .q => bits true true
  | .r => bits false false
  | .s => bits false true
  | .x _ => bits b false
  | .y _ => bits b true

@[simp] theorem plan_entry (b : Bool) (i : Fin M) (c j : Bool) :
    plan b (entry i c j).val = bits b c := by cases c <;> rfl

theorem plan_mono (b : Bool) : Monotone (plan (M := M) b) := by
  intro x y h
  change precedes _ _ at h
  cases x <;> cases y <;> simp [precedes] at h <;> cases b <;> simp only [plan] <;> decide

theorem plan_key (M : ℕ) : OnSkeleton (outside M) (plan false) := by
  refine ⟨?_,fun _ _ _ _ h => plan_mono _ h⟩
  intro x y hx hy h
  cases x <;> cases y <;> simp [plan] at * <;>
    exact (by have := bits_unique _ _ _ _ h; simp at this)

theorem plan_fixed (b : Bool) (x : V M) (hx : x ∉ outside M) : plan b x = plan false x := by
  cases x <;> simp [plan] at *

theorem plan_pair (i : Fin M) (b : Bool) (v : BooleanExtensions.Cube 2) :
    demand idx i (plan b) v ≤ 2 ∧
    (0 < demand idx i (plan b) v → ∃ c, bits b c = v) := by
  letI : DecidableEq (Fin M) := fun a b => Classical.propDecidable (a = b)
  let T := univ.filter fun x : outside M => idx x = i ∧ plan b x.val = v
  have shape (x : outside M) (hx : x ∈ T) : ∃ c j, x = entry i c j ∧ bits b c = v := by
    obtain ⟨k,c,j,rfl⟩ := external x
    obtain ⟨h,q⟩ := (mem_filter.mp hx).2
    rw [idx_entry] at h
    subst k
    exact ⟨c,j,rfl,(plan_entry _ _ _ _).symm.trans q⟩
  change (T.card : ℝ) ≤ 2 ∧ (0 < (T.card : ℝ) → _)
  by_cases h : T.Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨c,j,_,e⟩ := shape x hx
    refine ⟨?_,fun _ => ⟨c,e⟩⟩
    have sub : T ⊆ univ.image (entry i c) := by
      intro y hy
      obtain ⟨d,k,rfl,g⟩ := shape y hy
      obtain rfl := (bits_unique _ _ _ _ (g.trans e.symm)).2
      exact mem_image.mpr ⟨k,mem_univ _,rfl⟩
    have t := (card_le_card sub).trans card_image_le
    rw [card_univ,Fintype.card_bool] at t
    exact_mod_cast t
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

def mix (M : ℕ) (i : Fin M) (f : V M → BooleanExtensions.Cube 2) : ℝ :=
  (pureRows (Fin M) (plan false) i f + pureRows (Fin M) (plan true) i f)/2

theorem mix_feasible (M : ℕ) :
    Feasible idx (plan false) (mix M) ((M : ℝ)+1) := by
  letI : DecidableEq (V M) := fun a b => Classical.propDecidable (a = b)
  refine ⟨plan_key M,⟨?_,?_⟩,?_,?_⟩
  · intro i f
    unfold mix pureRows
    split <;> split <;> norm_num
  · intro i
    simp [mix,pureRows,← sum_div,sum_add_distrib]
  · intro i f h
    by_cases a : plan false = f
    · subst f
      exact ⟨plan_mono _,plan_fixed _⟩
    by_cases b : plan true = f
    · subst f
      exact ⟨plan_mono _,plan_fixed _⟩
    simp [mix,pureRows,a,b] at h
  · intro v
    have occ : occupied (outside M) (plan false) v ≤ 1 := by
      unfold occupied
      norm_cast
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx,e⟩ := mem_filter.mp hx
      obtain ⟨hy,d⟩ := mem_filter.mp hy
      exact (plan_key M).1 ((mem_sk _ _).mp hx) ((mem_sk _ _).mp hy) (e.trans d.symm)
    have row (i : Fin M) :
        ∑ f, mix M i f * demand idx i f v ≤ 1 := by
      simp only [mix,pureRows,div_mul_eq_mul_div,add_mul,ite_mul,one_mul,zero_mul,
        ← sum_div,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
      obtain ⟨a,u⟩ := plan_pair i false v
      obtain ⟨b,w⟩ := plan_pair i true v
      by_cases x : 0 < demand idx i (plan false) v
      · by_cases y : 0 < demand idx i (plan true) v
        · obtain ⟨c,hc⟩ := u x
          obtain ⟨d,hd⟩ := w y
          cases (bits_unique _ _ _ _ (hc.trans hd.symm)).1
        · linarith
      · linarith
    have q := sum_le_sum (s := univ) (fun i _ => row i)
    have l : load (demand idx) (mix M) v ≤ M := by
      simpa [load] using q
    rw [add_comm (M:ℝ)]
    exact add_le_add occ l

theorem exact_cost (M : ℕ) : (4*(M:ℝ)+4) ∈ costs (idx (M := M)) := by
  refine ⟨2,by rw [skeleton_size]; decide,_,_,_,mix_feasible M,?_⟩
  ring

theorem lambda_exact (M : ℕ) : Lambda (idx (M := M)) = 4*(M:ℝ)+4 := by
  refine le_antisymm (Lambda_le _ (exact_cost M)) ?_
  simpa using (sandwich (idx (M := M))).1

#print axioms components
#print axioms skeleton_size
#print axioms mix_feasible
#print axioms lambda_exact
end
end FourChains
