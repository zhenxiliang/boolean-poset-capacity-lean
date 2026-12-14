import LongBins
import LongGroups
import LongCriticalUpper

/-! Convert disjoint finite-group suffix chains to standard embeddings
and account for all integer rounding errors. -/
namespace LongChains.Critical
open Real Filter Finset SymmetricChains BooleanExtensions
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {N k : ℕ} {G : Type} [Fintype G]

def lengths (K : ℕ → ℕ) (q : G → ℕ) (N : ℕ) (g : G) := (q g+1)*K N

theorem packed_slots {K : ℕ → ℕ} {q : G → ℕ} {p : G → ℝ}
    (hn : 0 < N) (hk : 0 < K N) (pack : Packed p (lengths K q) N) :
    ∑ g, ⌊p g * (width N:ℝ)⌋₊ * q g ≤ standardMax N (K N)+2 := by
  obtain ⟨f,inj,mono⟩ := pack
  let I := Σ g, Fin ⌊p g * (width N:ℝ)⌋₊
  let len := fun x : I => lengths K q N x.1
  let z (x : I) (j : ℕ) := if h : j < len x then f ⟨x.1,x.2,⟨j,h⟩⟩ else ∅
  have eq (x : I) (j : ℕ) (h : j < len x) : z x j = f ⟨x.1,x.2,⟨j,h⟩⟩ := dif_pos h
  have up (i : I) (t u : ℕ) (le : t ≤ u) (hu : u < len i) : z i t ⊆ z i u := by
    rw [eq _ _ (le.trans_lt hu),eq _ _ hu]
    exact (mono i.1 i.2).monotone (show (⟨t,le.trans_lt hu⟩ : Fin (len i)) ≤ ⟨u,hu⟩ from le)
  have unique (x y : I) (t u : ℕ) (ht : t < len x) (hu : u < len y)
      (e : z x t = z y u) : x = y ∧ t = u := by
    rw [eq _ _ ht,eq _ _ hu] at e
    have a := inj e
    exact ⟨congrArg (fun v => (⟨v.1,v.2.1⟩ : I)) a,congrArg (fun v => v.2.2.val) a⟩
  let T : Tiling N := ⟨I,len,z,up,unique⟩
  have le := le_standardMax hk (T.pack hn hk le_rfl)
  apply le_trans _ ((T.survive hk).trans (Nat.add_le_add_right le _))
  change _ ≤ ∑ i : I, slots (K N) (len i)
  rw [Fintype.sum_sigma]
  apply sum_le_sum
  intro g _
  have sm : q g ≤ slots (K N) ((q g+1)*K N) := by
    rw [slots,Nat.le_div_iff_mul_le hk,add_mul,one_mul]
    omega
  simpa [len,lengths] using sum_le_sum
    (s:=univ (α:=Fin ⌊p g*(width N:ℝ)⌋₊)) (fun _ _ => sm)

theorem width_grows : Tendsto (fun N : ℕ => (width N:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1] with N hN
  have c := Nat.choose_le_middle 1 N
  rw [Nat.choose_one_right] at c
  exact_mod_cast c

theorem floor_loss (p : G → ℝ) (q : G → ℕ) (N : ℕ)
    (lower : ∑ g, ⌊p g * (width N:ℝ)⌋₊ * q g ≤ standardMax N k + 2) :
    ∑ g, p g*(q g:ℝ) - ((∑ g, (q g:ℝ))+2)/(width N:ℝ) ≤ (standardMax N k:ℝ)/width N := by
  have w := width_pos N
  have row (g : G) :
      p g*(q g:ℝ)*width N ≤ (⌊p g*(width N:ℝ)⌋₊:ℝ)*q g + q g := by
    nlinarith only [mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (p g*(width N:ℝ))).le
      (Nat.cast_nonneg (α:=ℝ) (q g))]
  have b := sum_le_sum (s:=univ) (fun g _ => row g)
  rw [←sum_mul,sum_add_distrib] at b
  have u : ∑ g, (⌊p g*(width N:ℝ)⌋₊:ℝ)*q g ≤ (standardMax N k:ℝ)+2 := by exact_mod_cast lower
  rw [sub_le_iff_le_add,←add_div,le_div_iff₀ w]
  linarith only [b,u]

variable {K : ℕ → ℕ} {c : ℝ}

def stdRatio (N k : ℕ) := (standardMax N k:ℝ)/width N

theorem discrete_to_groups (discrete : DiscreteClaim) [Nonempty G] [DecidableEq G]
    (p D : G → ℝ) (len : ℕ → G → ℕ) (pp : ∀ g, 0 < p g) (pd : ∀ g, 0 < D g)
    (ht : ∀ g, Tendsto (fun N => (len N g:ℝ)/√(N:ℝ)) atTop (𝓝 (D g)))
    (cuts : ∀ S : Finset G, S.Nonempty → ∑ g ∈ S, p g*D g < J (∑ g ∈ S,p g)) :
    ∀ᶠ N in atTop, Packed p len N := by
  obtain ⟨L,b,w,bp,wp,good,boxes⟩ := finite_boxes p D pp cuts
  exact discrete p D len pp pd ht L b w bp wp good boxes

theorem eventually_pos (pc : 0 < c)
    (kc : Tendsto (fun n => (K n:ℝ)/√(n:ℝ)) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 0 < K n := by
  filter_upwards [kc.eventually (lt_mem_nhds pc)] with n p
  by_contra! e
  simp [Nat.eq_zero_of_le_zero e] at p

theorem standard_lower_limit (discrete : DiscreteClaim) (pc : 0 < c)
    (kc : Tendsto (fun n => (K n:ℝ)/√(n:ℝ)) atTop (𝓝 c))
    {y : ℝ} (lt : y < F c) : ∀ᶠ n in atTop, y < stdRatio n (K n) := by
  have f := F_positive pc
  obtain ⟨a,h,lt1⟩ := exists_between (show max 0 (y/F c) < 1 from
    max_lt (by norm_num) ((div_lt_one f).mpr lt))
  obtain ⟨pa,ya⟩ := max_lt_iff.mp h
  have above := (div_lt_iff₀ f).mp ya
  obtain ⟨G,fin,ne,de,p,q,pp,pq,val,cuts⟩ := strict_groups pc pa lt1
  have lengths_ok (g : G) :
      Tendsto (fun N => (lengths K q N g:ℝ)/√(N:ℝ)) atTop (𝓝 (((q g:ℝ)+1)*c)) := by
    apply (kc.const_mul ((q g:ℝ)+1)).congr'
    exact Eventually.of_forall fun N => by simp [lengths,mul_div_assoc]
  let D := fun g => ((q g:ℝ)+1)*c
  have pack := discrete_to_groups discrete p D (lengths K q) pp
    (fun g => by unfold D; positivity) lengths_ok cuts
  have err := tendsto_const_nhds.div_atTop (a:=(∑ g, (q g:ℝ))+2) width_grows
  have co := err.const_sub (a*F c)
  rw [sub_zero] at co
  filter_upwards [pack,co.eventually (lt_mem_nhds above),eventually_ge_atTop 1,
    eventually_pos pc kc] with N packed approx hn pk
  have u := floor_loss p q N (packed_slots hn pk packed)
  rw [val] at u
  exact approx.trans_le u

#print axioms standard_lower_limit
end
end LongChains.Critical
