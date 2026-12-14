import Capacity10

/- Independent type checks for the extension chapters. This file can be
   checked from lean/ with lake env lean ../reviews/extensions/AuditE.lean.
   The types below do not accept a discrete packing principle as input. -/
namespace AuditE
open Finset Filter Real BooleanExtensions MeasureTheory
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1300000

section Probability
open TestRounding Moment Slots
/-- The expected shortfall is for genuine matchings, regardless of the
    number of choices of colour outside the two specified ranks. -/
theorem expected_shortfall {I : Type} [Fintype I] {N q l r : ℕ}
    (P : Finset (Fin N) → Law (Option I)) (i : I)
    (big : 32 ≤ N) (hq : 0 < q) (lo : N/4 ≤ l) (lr : l < r) (hi : r+N/4 ≤ N)
    (left : ∀ X : Finset (Fin N), X.card = l →
       (P X).w (some i) = (N.choose (N/2):ℝ)/q/N.choose l)
    (right : ∀ X : Finset (Fin N), X.card = r →
       (P X).w (some i) = (N.choose (N/2):ℝ)/q/N.choose r) :
    ∃ (T : (Cube N → Option I) → Finset (Cube N))
      (prev : (Cube N → Option I) → Cube N → Cube N),
      (∀ z, T z ⊆ painted z i r ∧ Set.InjOn (prev z) (T z) ∧
        ∀ Y ∈ T z, prev z Y ∈ painted z i l ∧ prev z Y ⊂ Y) ∧
      (joint P).avg (fun z => ((painted z i l).card:ℝ) - (T z).card) ≤
        2*(N.choose (N/2):ℝ)*(price q / N) := by
  have hp : Painted P i q l :=
    ⟨fun X h => left X (mem_layer.mp h),lo,by omega⟩
  have hq' : Painted P i q r :=
    ⟨fun X h => right X (mem_layer.mp h),by omega,hi⟩
  choose T prev sub miss inj edge using fun z : Cube N → Option I =>
    (protects i hq lr (by omega) z).matching (stepError_nn _ _ _ _ _)
  refine ⟨T,prev,?_,?_⟩
  · intro z
    refine ⟨sub z,inj z,fun Y hY => ⟨(edge z Y hY).1,?_⟩⟩
    have a := (painted_info (edge z Y hY).1).1
    have b := (painted_info (sub z hY)).1
    exact ⟨(edge z Y hY).2, fun h => by have := card_le_card h; omega⟩
  · apply le_trans _ (step_mean big hq hp hq' lr)
    apply Law.avg_le
    intro z
    exact sub_le_iff_le_add'.mpr (miss z)
end Probability

section Critical
open LongChains LongChains.Critical

/-- (C), expanding attainable counts, lengths, ranks and disjointness. -/
theorem cuts {G : Type} [Fintype G] (p D : G → ℝ) (l : ℕ → G → ℕ)
    (pp : ∀ g, 0 < p g) (pd : ∀ g, 0 < D g)
    (lim : ∀ g, Tendsto (fun N => (l N g:ℝ)/√(N:ℝ)) atTop (𝓝 (D g))) :
    (∃ m : ℕ → G → ℕ, (∀ g, Tendsto (fun N => (m N g:ℝ)/N.choose (N/2)) atTop (𝓝 (p g))) ∧
      ∀ᶠ N in atTop, ∃ f : (Σ g, Fin (m N g) × Fin (l N g)) → Finset (Fin N),
        Function.Injective f ∧ ∀ g i, StrictMono fun j => f ⟨g,i,j⟩) ↔
    ∀ S : Finset G, S.Nonempty →
      ∑ g ∈ S, p g*D g ≤ ∫ x, min (∑ g ∈ S,p g) (exp (-2*x^2)) :=
  criterion pp pd lim

theorem allocation_real {G : Type} [Fintype G] (p D : G → ℝ)
    (l : ℕ → G → ℕ) (u : G → ℝ → ℝ) (ε : ℝ)
    (pp : ∀ g, 0 < p g) (pd : ∀ g, 0 < D g)
    (lim : ∀ g, Tendsto (fun N => (l N g:ℝ)/√(N:ℝ)) atTop (𝓝 (D g)))
    (bounds : ∀ g x, 0 ≤ u g x ∧ u g x ≤ 1)
    (int : ∀ g, ∫ x, u g x = D g)
    (cost : ∀ᵐ x, ∑ g, p g * u g x ≤ exp (-2*x^2)) (pe : 0 < ε) :
    ∀ᶠ N in atTop, ∃ m : G → ℕ, (∀ g, (p g - ε)*N.choose (N/2) ≤ m g) ∧
      ∃ f : (Σ g, Fin (m g) × Fin (l N g)) → Finset (Fin N),
        Function.Injective f ∧ ∀ g i, ∀ ⦃j j'⦄, j < j' → f ⟨g,i,j⟩ ⊂ f ⟨g,i,j'⟩ :=
  continuous_allocation pp pd lim u (fun g => Eventually.of_forall (bounds g)) int cost ε pe

theorem max_explicit (N k : ℕ) (h : 0 < N) (hk : 0 < k) :
    IsGreatest {M | ∃ f : Original k M → Finset (Fin (N+1)),
      Function.Injective f ∧ Monotone f} (maxRows (N+1) k) :=
  ⟨max_spec h k,fun _ t => le_maxRows hk t⟩

def gaussianTail (z : ℝ) := ∫ x in Set.Ici z, exp (-(x^2/2))

theorem window (K : ℕ → ℕ) (c : ℝ) (pc : 0 < c)
    (kc : Tendsto (fun n => (K n:ℝ)/√(n:ℝ)) atTop (𝓝 c)) :
    ∃ v : ℝ,
      Tendsto (fun n => (maxRows (n+1) (K n):ℝ)/n.choose (n/2)) atTop (𝓝 v) ∧
      Tendsto (fun n => (standardMax n (K n):ℝ)/n.choose (n/2)) atTop (𝓝 v) ∧
      IsLeast ((fun z => gaussianTail z / (2*c-z)) '' Set.Ico c (2*c)) v ∧
      (c ≤ critical → v = gaussianTail c / c) ∧
      (critical < c → ∃ z, c < z ∧ z < 2*c ∧
        z + gaussianTail z / exp (-(z^2/2)) = 2*c ∧ v = exp (-(z^2/2))) ∧
      Tendsto (fun n => 1 - Blocks.Lambda
        (index 0 (K n) (maxRows (n+1) (K n)) 0 false)/(2:ℝ)^(n+1))
        atTop (𝓝 (1-√(2/π)*c*v)) := by
  have idT : gaussianTail = T := funext fun z => (tail_integral z).symm
  rw [idT]
  obtain ⟨u,s,m,a,b⟩ := critical_window pc kc
  exact ⟨F c,u,s,m,a,b,critical_capacity pc kc⟩

/-- The budget maximum can be taken over one row per complement,
    with no geometric restriction at all on the competing skeleton. -/
theorem budget_max (k M B : ℕ) :
    IsGreatest {v | ∃ A : Set (Original k M), (skeleton A).card ≤ B ∧
        v = Blocks.Lambda (fun _ : A => ())} (strongest k M B) := by
  obtain ⟨⟨A,I,inst,idx,h,same,eq⟩,best⟩ := strongest_spec k M B
  refine ⟨⟨A,h,eq.trans (Blocks.Lambda_invariant same (fun _ _ _ => rfl))⟩,?_⟩
  rintro v ⟨S,b,e⟩
  exact best ⟨S,Unit,inferInstance,fun _ => (),b,fun _ _ _ => rfl,e⟩

theorem critical_budget (K C : ℕ → ℕ) (c : ℝ) (pc : 0 < c)
    (kc : Tendsto (fun n => (K n:ℝ)/√(n:ℝ)) atTop (𝓝 c))
    (sub : Tendsto (fun n => (C n : ℝ)/((maxRows (n+1) (K n)+1 : ℕ):ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, ¬ ∃ f : Original (K n) (maxRows (n+1) (K n)+1) → Finset (Fin (n+1)),
        Function.Injective f ∧ Monotone f) ∧
    Tendsto (fun n => 1 - strongest (K n) (maxRows (n+1) (K n)+1) (C n)/2^(n+1)) atTop
        (𝓝 (1-√(2/π)*c*F c)) :=
  critical_skeleton pc kc sub

theorem small_budget (K C : ℕ → ℕ)
    (big : ∀ᶠ n in atTop, 2 ≤ K n)
    (kc : Tendsto (fun n => (K n:ℝ)/√(n:ℝ)) atTop (𝓝 0))
    (sub : Tendsto (fun n => (C n:ℝ)/((maxRows (n+1) (K n)+1 : ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (1 - strongest (K n) (maxRows (n+1) (K n)+1) (C n)/2^(n+1)) *
       √((n:ℝ)+1) / ((K n-1:ℕ):ℝ)) atTop (𝓝 (√(2/π))) :=
  strongest_limit ⟨big,kc⟩ sub

/-- The specific cutoff in Obstructions §3 works also for the *first*
    forbidden number of rows. Here m counts free bits, N = m + 1. -/
theorem cutoff_slack (m h : ℕ) (hm : 256 ≤ m) (hh : 4 ≤ h) :
    let N := m+1
    let k := min (h/2) (Nat.sqrt N)
    let M := maxRows (N+1) k + 1
    Blocks.Decomposition (index 0 k M 0 false) h ∧
    Blocks.rStar (index 0 k M 0 false) = 2 ∧
    ¬Admits (Original k M) (N+1) ∧
    min (1:ℝ) ((h:ℝ)/√(m:ℝ)) ≤
       768*(1-Blocks.Lambda (index 0 k M 0 false)/(2:ℝ)^(N+1)) := by
  let N := m+1
  let k := min (h/2) (Nat.sqrt N)
  let M := maxRows (N+1) k + 1
  have hn : 256 ≤ N := by unfold N; omega
  have low : 16 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr hn
  have hk : 2 ≤ k := by unfold k; omega
  have ks : k^2 ≤ N := Nat.le_sqrt'.mp (min_le_right _ _)
  have fit : k+2 ≤ N := by nlinarith
  have mn : 0 < m := by omega
  have np : 0 < N := by omega
  refine ⟨components (k:=k) _ _ _ _ (by unfold k; omega) (by omega),original_star _ _,
    exceeds (N+1) (by omega : 0 < k),?_⟩
  let x := Blocks.Lambda (index 0 k M 0 false)/(2:ℝ)^(N+1)
  have cut : (k:ℝ)*maxRows (N+1) k + middle N (k-1) + 2 ≤ (2:ℝ)^N := by
    exact_mod_cast (maximum_bounds hk fit).2
  have cap : x ≤ 1-(middle N (k-1):ℝ)/2^N + ((k:ℝ)+2)/2^N := by
    unfold x M
    rw [original_lambda,pow_succ]
    push_cast
    field_simp
    rw [mul_comm ((2:ℝ)^N),←div_div,div_le_div_iff_of_pos_right (by positivity)]
    linarith only [cut,show (0:ℝ) ≤ k by positivity]
  have gain : (k:ℝ)/√(N:ℝ) ≤ 128*(1-x) := by
    rw [div_le_iff₀ (by positivity),mul_right_comm]
    exact short_fraction hn hk (by omega) cap
  have bound : min (1:ℝ) ((h:ℝ)/√(m:ℝ)) ≤ 6*((k:ℝ)/√(N:ℝ)) := by
    rw [←mul_div_assoc]
    by_cases eq : h/2 ≤ Nat.sqrt N
    · have sm : (h:ℝ) ≤ 3*k := by exact_mod_cast (show h ≤ 3*k by unfold k; omega)
      have rt : √(N:ℝ) ≤ 2*√(m:ℝ) := by
        rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity)]
        unfold N
        push_cast
        linarith [show (256:ℝ) ≤ m by exact_mod_cast hm]
      apply (min_le_right _ _).trans
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul sm rt (by positivity) (by positivity)]
    · apply (min_le_left _ _).trans
      rw [one_le_div (by positivity),sqrt_le_left (by positivity)]
      exact_mod_cast (show N ≤ (6*k)^2 by
        have e : k = Nat.sqrt N := min_eq_right (by omega)
        rw [e]
        nlinarith only [Nat.lt_succ_sqrt N,low])
  have done : min (1:ℝ) ((h:ℝ)/√(m:ℝ)) ≤ 768*(1-x) := by linarith only [bound,gain]
  exact done

end Critical

section HeightTwo
open Boxes OrdRanks.BoxesGap

theorem all_skeletons (M b : ℕ) (p : 1 ≤ M) (t : 1 ≤ b)
    (A : Set (Q M b)) (I : Type) [Fintype I] (idx : A → I)
    (small : (skeleton A).card ≤ M / 16) :
    Blocks.Lambda idx = (Fintype.card (Q M b):ℝ) ∧
    dim (Q 1 b) = 2*Nat.clog 2 b + if b = 2^(Nat.clog 2 b) then 1 else 0 := by
  refine ⟨?_,single_dim t⟩
  rw [every_skeleton idx p t (by omega),card_Q]
  push_cast
  rfl

theorem true_max (b : ℕ) (pb : 1 ≤ b) (n : ℕ) :
    IsGreatest {M | ∃ f : Q M b → Finset (Fin n), Function.Injective f ∧ Monotone f}
      (maxCopies n b) :=
  ⟨max_real pb n,fun _ h => le_csSup (bounded pb n) h⟩

def H (p : ℝ) := -p * logb 2 p - (1-p) * logb 2 (1-p)

theorem entropy_formula : H = entropy := by
  funext p
  simp only [H,entropy,binEntropy,logb,Real.log_inv]
  ring

theorem height_two_limit {α : ℝ} {b : ℕ → ℕ} (p : 0 < α) (u : α < 1/2)
    (pb : ∀ i, 1 ≤ b i)
    (lim : Tendsto (fun i => logb 2 (b i:ℝ)/((2*i:ℕ):ℝ)) atTop (𝓝 α)) :
    ∃! β : ℝ, ((0 < β ∧ β < 1/4) ∧ H (2*β) = 2*α) ∧
      Tendsto (fun i => logb 2 (maxCopies (2*i) (b i):ℝ)/((2*i:ℕ):ℝ)) atTop
        (𝓝 (H (1/2-β)-α)) ∧ H (1/2-β)-α < 1-α := by
  rw [entropy_formula]
  obtain ⟨β,h,uniq⟩ := choose_beta p u
  exact ⟨β,⟨h,copy_limit pb lim h.1.1 h.1.2 h.2⟩,fun x hx => uniq x hx.1⟩

/-- The cone and rank tests use the same assignment in the shorter cube. -/
theorem separate_tests {M b n : ℕ} (h : Pass M b n) :
    Fintype.card (Q M b) ≤ 2^n ∧
    (∀ A : Set (Q M b), Connected A → dim A ≤ n) ∧
    (∀ (A : Set (Q M b)) (I : Type) (_ : Fintype I) (idx : A → I),
       16*(skeleton A).card ≤ M → Blocks.Lambda idx = (Fintype.card (Q M b) : ℝ)) ∧
    ∃ t : Q M b → Fin (n+1), StrictMono t ∧
      (∀ j, (univ.filter (fun x => t x = j)).card ≤ n.choose j.val) ∧
      ∀ x, (univ.filter (fun y => y ≤ x)).card ≤ 2^(t x).val ∧
           (univ.filter (fun y => x ≤ y)).card ≤ 2^(n-(t x).val) := by
  obtain ⟨t,⟨strict,counts⟩,cones⟩ := h.ranks
  exact ⟨h.size,h.component,h.prefixLP,t,strict,counts,cones⟩

/-- Rule out a spurious limit caused by Lean's value of log at zero. -/
theorem eventual_nonzero {α : ℝ} {b : ℕ → ℕ} (p : 0 < α) (u : α < 1/2)
    (pb : ∀ i, 1 ≤ b i)
    (lim : Tendsto (fun i => rate2 (2*i) (b i)) atTop (𝓝 α)) :
    ∀ᶠ i in atTop, 0 < maxCopies (2*i) (b i) := by
  obtain ⟨β,⟨⟨bl,bu⟩,eq⟩,_⟩ := choose_beta p u
  obtain ⟨a,ba,au⟩ := exists_between bu
  have cmp : Tendsto (fun i => rate (2*i) (b i)) atTop (𝓝 (α*log 2)) := by
    simpa only [rate_conv] using lim.mul_const (log 2)
  rw [entropy,div_eq_iff Boxes.log_two.ne',mul_assoc] at eq
  have h : 2*(α*log 2) < binEntropy (2*a) := by
    rw [← eq]
    apply binEntropy_strictMonoOn
    · constructor <;> linarith
    · constructor <;> linarith
    · linarith
  exact (low_comp pb cmp (bl.trans ba) au h).mono (fun _ z => z.1)

end HeightTwo

section Ranks
open OrdRanks Asymptotics

theorem bins (P : Type) [Fintype P] [PartialOrder P] (m : ℕ) :
    rho P ≤ m ↔ ∃ t : P → Fin (m+1), StrictMono t ∧
      ∀ j, (univ.filter (fun x => t x = j)).card ≤ m.choose j.val :=
  rho_iff

theorem spectrum_dp {m N d : ℕ} (lo : m+1 ≤ N) (hi : N ≤ 2^m) :
    (∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
      Fintype.card P = N ∧ rho P = m ∧ dim P = d) ↔ m ≤ d ∧ d ≤ compressed N m := by
  rw [compute_G lo hi]
  exact (spectrum (by omega : 0 < N)).2.trans
    ⟨fun h => h.2.2,fun h => ⟨lo,hi,h⟩⟩

theorem by_height {N h d : ℕ} (p : 0 < h) :
    (∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
      Fintype.card P = N ∧ Height P h ∧ dim P = d) ↔
    h ≤ N ∧ max (Nat.clog 2 N) (h-1) ≤ d ∧
      d ≤ (if N = h then h-1 else
         let j := max 1 (Nat.log 2 ((N-h)/h))
         j*h+(N-h)/2^j) :=
  height_spectrum p

theorem R1 {N r m d : ℕ} (lo : r+m+1 ≤ N) (hi : N ≤ 2^(r+m)) :
    ((∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
      Fintype.card P = N ∧ pre P m = r ∧ m ≤ rho P ∧ dim P = d) ↔
      r+m ≤ d ∧ d ≤ r + G (min (N-r) (2^m)) m) ∧
    ((∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
      Fintype.card P = N ∧ pre P m = r ∧ rho P = r+m ∧ dim P = d) ↔
      r+m ≤ d ∧ d ≤ r + G (min (N-r) (2^m)) m) ∧
    ((∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
      Fintype.card P = N ∧ pre P m = r ∧ rho P = r+m ∧ Height P (r+m+1) ∧
        dim P = d ∧ span P = d) ↔ r+m ≤ d ∧ d ≤ r + G (min (N-r) (2^m)) m) := by
  have h : Relaxed N r m d ↔ r+m ≤ d ∧ d ≤ r + G (min (N-r) (2^m)) m :=
    (joint_spectrum (by omega : 0 < N)).2.trans ⟨fun a => a.2.2,fun a => ⟨lo,hi,a⟩⟩
  have e (u : r+m ≤ d ∧ d ≤ r + G (min (N-r) (2^m)) m) :=
    joint_span_witness lo hi u.1 u.2
  refine ⟨h,⟨?_,?_⟩,⟨?_,e⟩⟩
  · rintro ⟨P,f,o,c,k,a,b⟩
    exact h.mp ⟨P,f,o,c,k,by omega,b⟩
  · intro u
    obtain ⟨P,f,o,c,k,a,_,b,_⟩ := e u
    exact ⟨P,f,o,c,k,a,b⟩
  · rintro ⟨P,f,o,c,k,a,_,b,_⟩
    exact h.mp ⟨P,f,o,c,k,by omega,b⟩

theorem R2 {P : Type} [PartialOrder P] [Fintype P] (L U : Finset P)
    (p : L.Nonempty) (q : U.Nonempty) (dis : Disjoint L U)
    (lo : ∀ x ∈ L, ∀ y ∉ L, x ≤ y) (hi : ∀ y ∈ U, ∀ x ∉ U, x ≤ y)
    (a : ∀ x ∈ L, ∀ y ∈ L, x ≤ y → x = y)
    (b : ∀ x ∈ U, ∀ y ∈ U, x ≤ y → x = y) :
    span P = dim {x : P // ¬(1 < L.card ∧ x ∈ L) ∧ ¬(1 < U.card ∧ x ∈ U)} +
      (if 1 < L.card then 1 else 0) + (if 1 < U.card then 1 else 0) :=
  Ends.formula ⟨p,q,dis,lo,hi,a,b⟩

theorem R3 (N s t : ℕ) (p : 0 < s) (u : s ≤ t+1) :
    ∃ B : ℕ, IsGreatest {v | ∃ S : Finset (Fin (t+1)), S.card = s ∧
        ∑ j ∈ S, t.choose j.val = v} B ∧
    ((∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
       Fintype.card P = N ∧ (∃ c : Fin (s+1) → P, StrictMono c) ∧
       (¬∃ c : Fin (s+1+1) → P, StrictMono c) ∧ rho P = t+1) ↔
       2^t-B+s < N ∧ N ≤ 2^(t+1)) := by
  refine ⟨largest t s,largest_spec p u,?_⟩
  constructor
  · rintro ⟨P,f,o,c,x,y,r⟩
    exact ((rank_height_spectrum p).mp ⟨P,f,o,c,⟨x,y⟩,r⟩).2
  · intro h
    obtain ⟨P,f,o,c,⟨x,y⟩,r⟩ := (rank_height_spectrum p).mpr ⟨u,h⟩
    exact ⟨P,f,o,c,x,y,r⟩

theorem linear :
    (fun n : ℕ => (dim (T n):ℝ) - ((n:ℝ)^2/(2*log 2) - (n:ℝ)/2*logb 2 n +
      (1/2+(1-log (2*π)/2)/log 2)*n)) =o[atTop] (fun n : ℕ => (n:ℝ)) := by
  simp_rw [show ∀ n, dim (T n) = D (bin n) from fun n => dim_K (bin_pos n)]
  exact linear_term

/-- This checks the graph-to-poset promise and equivalence without the
    shorthand G.Yes. It makes no computational complexity assertion. -/
theorem clique (G : Clique.Instance) :
    Fintype.card G.Point = 2^G.m ∧
    Fintype.card G.Point ≤ 64*(G.v+G.w+2)^2 ∧
    Height G.Point (G.m+1) ∧
    (rho G.Point = G.m ∨ rho G.Point = G.m+1) ∧
    ((∃ t : G.Point → Fin (G.m+1), StrictMono t ∧
       ∀ j, (univ.filter (fun x => t x = j)).card ≤ G.m.choose j.val) ↔
     ∃ S : Finset (Fin G.v), S.card = G.k ∧ ∀ X ⊆ S, X.card = 2 → ∃ e, G.edge e = X) := by
  obtain ⟨size,bound,height,pr,_⟩ := Clique.Instance.Point.reduction G
  exact ⟨size,bound,height,pr,Clique.Instance.Point.correct G⟩

theorem amplification_exact {P : Type} [PartialOrder P] [Fintype P]
    (ends : ∃ x y : P, (∀ z, x ≤ z) ∧ ∀ z, z ≤ y) (m k : ℕ) :
    Fintype.card (amplify P m).carrier = (dim (T m)+2)*Fintype.card P ∧
    (dim P ≤ k ↔ ∃ f : (amplify P m).carrier →
      Finset (Fin ((dim (T m)+2)*(k+1)-1-m)) × T m,
        Function.Injective f ∧ Monotone f) := by
  rw [show dim (T m) = D (bin m) from dim_K (bin_pos m)]
  obtain ⟨sz,eq⟩ := amplification ends m k
  exact ⟨sz,eq.trans prefix_iff⟩

theorem full_row (m : ℕ) :
    dim (T m) = (∑ j : Fin (m+1), Nat.clog 2 (m.choose j.val)) +
      (if m = 0 then 0 else if m ≤ 3 then 1 else if ∃ k : ℕ, m = 2^k then 2 else 0) := by
  rw [show dim (T m) = D (bin m) from dim_K (bin_pos m),full_formula,bonus,power_iff]
  simp only [bits,bin]
  split_ifs <;> norm_num

theorem G_three {n : ℕ} (l : 4 ≤ n) (r : n ≤ 8) : G n 3 = n/2+1 := by
  obtain ⟨a,⟨p,u,t⟩,e⟩ := G_spec (m:=3) l r
  have z : a 0 = 1 := le_antisymm (u 0) (p 0)
  have w : a 3 = 1 := le_antisymm (u 3) (p 3)
  have b : a 1 ≤ 3 := u 1
  have c : a 2 ≤ 3 := u 2
  have x : a 1 = 1 ∨ a 1 = 2 ∨ a 1 = 3 := by have := p 1; omega
  have y : a 2 = 1 ∨ a 2 = 2 ∨ a 2 = 3 := by have := p 2; omega
  have tot : 1 + (a 1 + (a 2 + 1)) = n := by
    rw [←t,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
    rw [z]
    change _ = 1 + (a 1 + (a 2 + a 3))
    rw [w]
  rw [←e,D_series,run,run,run,run,run,←tot]
  change (step (step (step (step (0,0) (a 0)) (a 1)) (a 2)) (a 3)).1 = _
  rw [z,w]
  have b4 : bits 4 = 2 := bits_pow 2
  have b5 : bits 5 = 3 := bits_succ 2
  rcases x with x|x|x <;> rcases y with y|y|y <;>
    simp [x,y,step,b4,b5]

theorem small_table :
    [4,5,6,7,8].map (fun n => G n 3) = [3,3,4,4,5] := by
  simp only [List.map_cons,List.map_nil]
  rw [G_three (n:=4) (by decide) (by decide), G_three (n:=5) (by decide) (by decide),
      G_three (n:=6) (by decide) (by decide), G_three (n:=7) (by decide) (by decide),
      G_three (n:=8) (by decide) (by decide)]

end Ranks

#print axioms expected_shortfall
#print axioms cuts
#print axioms allocation_real
#print axioms max_explicit
#print axioms window
#print axioms budget_max
#print axioms critical_budget
#print axioms small_budget
#print axioms cutoff_slack
#print axioms all_skeletons
#print axioms true_max
#print axioms entropy_formula
#print axioms height_two_limit
#print axioms eventual_nonzero
#print axioms separate_tests
#print axioms OrdRanks.BoxesGap.linear_gap
#print axioms bins
#print axioms spectrum_dp
#print axioms by_height
#print axioms R1
#print axioms R2
#print axioms R3
#print axioms linear
#print axioms full_row
#print axioms G_three
#print axioms small_table
#print axioms clique
#print axioms amplification_exact

end
end AuditE

