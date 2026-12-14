import LongTruncation

/-! Finite groups of suffix chains attaining the continuous optimum.
A positive fraction of each group leaves all cuts strictly feasible. -/
namespace LongChains.Critical
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {c p a : ℝ} {q : ℕ}

def GroupPlan (c : ℝ) : Prop :=
  ∃ (G : Type) (_ : Fintype G) (_ : Nonempty G) (_ : DecidableEq G)
    (p : G → ℝ) (q : G → ℕ),
    (∀ g, 0 < p g) ∧ (∀ g, 0 < q g) ∧
    (∑ g, p g * q g = F c) ∧
    ∀ S : Finset G, S.Nonempty →
      ∑ g ∈ S, p g * (((q g:ℝ)+1)*c) ≤ J (∑ g ∈ S, p g)

theorem single_plan (pp : 0 < p) (pq : 0 < q) (val : p*q = F c)
    (cut : p*(((q:ℝ)+1)*c) ≤ J p) : GroupPlan c := by
  refine ⟨Unit,inferInstance,inferInstance,inferInstance,fun _ => p,fun _ => q,
    fun _ => pp,fun _ => pq,by simpa,?_⟩
  intro S h
  have eq : S = {()} := by
    obtain ⟨u,hu⟩ := h
    ext x
    cases u; cases x; simp [hu]
  rw [eq,sum_singleton,sum_singleton]
  exact cut

theorem large_plan (h : critical < c) : GroupPlan c := by
  have pc := critical_pos.trans h
  obtain ⟨l,_,e⟩ := at_large h
  apply single_plan (q:=1) (A_pos (best c)) (by decide)
  · simp [F_large h]
  rw [J_at (pc.trans l).le,e,Nat.cast_one]
  exact le_of_eq (by ring)

theorem small_plan (pc : 0 < c) (h : c ≤ critical) : GroupPlan c := by
  let q := ⌊R c/c⌋₊
  let θ := R c/c - q
  have sq : 1 ≤ R c/c := (one_le_div pc).mpr ((below pc).mp h)
  have pq : 0 < q := Nat.floor_pos.mpr sq
  have nn : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have lt : θ < 1 := by unfold θ; linarith [Nat.lt_floor_add_one (R c/c)]
  have e : ((q:ℝ)+θ)*c = R c := by unfold θ; rw [add_sub_cancel,div_mul_cancel₀ _ pc.ne']
  have val : A c * ((q:ℝ)+θ) = F c := by
    rw [F_small h,eq_div_iff pc.ne',mul_assoc,e,mul_comm,R_mul]
  have eq : A c * (((q:ℝ)+θ+1)*c) = J (A c) := by
    rw [J_at pc.le,add_mul,e,one_mul,add_comm (R c)]
  rcases nn.eq_or_lt with ze|pos
  · rw [←ze,add_zero] at val eq
    exact single_plan (A_pos _) pq val eq.le
  let p : Bool → ℝ := fun b => if b then θ*A c else (1-θ)*A c
  let Q : Bool → ℕ := fun b => if b then q+1 else q
  have small : p false * (((Q false:ℝ)+1)*c) ≤ J (p false) := by
    have l := truncation pc h (sub_pos.mpr lt) (show 1-θ ≤ 1 by linarith)
    apply le_trans _ l
    apply mul_le_mul_of_nonneg_left _ (mul_pos (sub_pos.mpr lt) (A_pos _)).le
    simp only [Q,Bool.false_eq_true,if_false]
    nlinarith only [e,mul_pos pos pc]
  have large : p true * (((Q true:ℝ)+1)*c) ≤ J (p true) := by
    have l := truncation pc h pos lt.le
    apply le_trans _ l
    apply mul_le_mul_of_nonneg_left _ (mul_pos pos (A_pos _)).le
    simp [Q]
    linarith only [e]
  refine ⟨Bool,inferInstance,inferInstance,inferInstance,p,Q,?_,?_,?_,?_⟩
  · intro b
    have := A_pos c
    have := sub_pos.mpr lt
    cases b <;> simp [p] <;> positivity
  · intro b; cases b <;> simp [Q,pq]
  · rw [Fintype.sum_bool,←val]
    simp [p,Q]
    ring
  · intro S hs
    have casesS : S = {false} ∨ S = {true} ∨ S = univ := by
      by_cases a : true ∈ S <;> by_cases b : false ∈ S
      · exact .inr (.inr (by ext x; cases x <;> simp [a,b]))
      · exact .inr (.inl (by ext x; cases x <;> simp [a,b]))
      · exact .inl (by ext x; cases x <;> simp [a,b])
      · obtain ⟨x,hx⟩ := hs
        cases x <;> contradiction
    rcases casesS with rfl|rfl|rfl
    · simpa using small
    · simpa using large
    · rw [Fintype.sum_bool,Fintype.sum_bool,show p true + p false = A c by simp [p]; ring,←eq]
      exact le_of_eq (by simp [p,Q]; ring)

theorem groups (pc : 0 < c) : GroupPlan c := by
  rcases le_or_gt c critical with h|h
  · exact small_plan pc h
  · exact large_plan h

theorem strict_groups (pc : 0 < c) (pa : 0 < a) (lt : a < 1) :
    ∃ (G : Type) (_ : Fintype G) (_ : Nonempty G) (_ : DecidableEq G)
      (p : G → ℝ) (q : G → ℕ),
      (∀ g, 0 < p g) ∧ (∀ g, 0 < q g) ∧
      (∑ g, p g * q g = a*F c) ∧
      ∀ S : Finset G, S.Nonempty →
        ∑ g ∈ S, p g * (((q g:ℝ)+1)*c) < J (∑ g ∈ S, p g) := by
  obtain ⟨G,f,n,d,p,q,pp,pq,val,cuts⟩ := groups pc
  refine ⟨G,f,n,d,fun g => a*p g,q,fun g => mul_pos pa (pp _),pq,?_,?_⟩
  · simp only [mul_assoc,←mul_sum,val]
  · intro S hS
    simp only [mul_assoc,←mul_sum]
    have pos := sum_pos (s:=S) (fun g _ => pp g) hS
    exact (mul_le_mul_of_nonneg_left (cuts S hS) pa.le).trans_lt (J_scale pos pa lt)

#print axioms strict_groups
end
end LongChains.Critical
