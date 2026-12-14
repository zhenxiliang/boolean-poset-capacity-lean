import Capacity10

/-!
External audit of the theorem statements in capacity.md and parallel/rounding.md.
Only the public entry point is imported. No assertions about the build are assumed.
-/
open BooleanExtensions Blocks Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace MainAudit
set_option maxHeartbeats 1500000

section
variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I]
  {A : Set P} {idx : A → I} {r h m n H : ℕ} {g : P → Cube r} {L : ℝ}

/-- State the crossing condition with two strict comparisons. A is the exterior. -/
def Partition (idx : A → I) (h : ℕ) :=
  (∀ i, (univ.filter fun x : A => idx x = i).card ≤ h) ∧
  (∀ x y : A, x < y → idx x = idx y) ∧
  ¬∃ (x y : A) (z : P), z ∉ A ∧ x.val < z ∧ z < y.val

omit [Fintype I] in
theorem partition_iff : Partition idx h ↔ Decomposition idx h := by
  constructor
  · rintro ⟨sm,one,cl⟩
    refine ⟨sm,?_,?_⟩
    · intro x y e
      rcases e.eq_or_lt with rfl|lt
      · rfl
      · exact one x y lt
    · intro x y z a b
      by_contra hz
      refine cl ⟨x,y,z,hz,a.lt_of_ne ?_,b.lt_of_ne ?_⟩
      · intro e; exact hz (e ▸ x.property)
      · intro e; exact hz (e.symm ▸ y.property)
  · intro d
    refine ⟨d.small,fun x y lt => d.component x y lt.le,?_⟩
    rintro ⟨x,y,z,hz,l,u⟩
    exact hz (d.clean x y z l.le u.le)

/-- The skeleton term in (1) really is an indicator. -/
theorem charge (k : OnSkeleton A g) (v : Cube r) :
    occupied A g v = if ∃ z ∉ A, g z = v then 1 else 0 := by
  unfold occupied
  split
  · rename_i e
    obtain ⟨z,zs,hz⟩ := e
    have eq : ((skeleton A).filter fun x => g x = v) = {z} := by
      ext x
      simp only [mem_filter,mem_sk,mem_singleton]
      exact ⟨fun h => k.1 h.1 zs (h.2.trans hz.symm),fun e => e.symm ▸ And.intro zs hz⟩
    rw [eq,card_singleton,Nat.cast_one]
  · rename_i e
    have eq : ((skeleton A).filter fun x => g x = v) = ∅ := by
      refine eq_empty_of_forall_not_mem fun z hz => ?_
      exact e ⟨z,(mem_sk _ _).mp (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    rw [eq,card_empty,Nat.cast_zero]

/-- Menu entries only prescribe values on their own block. Values at all
other arguments are ignored. Repetitions and zero weights are permitted. -/
def Menu (idx : A → I) (g : P → Cube r) (L : ℝ) : Prop :=
  OnSkeleton A g ∧ ∃ (J : Type) (_ : Fintype J) (p : I → J → ℝ)
      (φ : I → J → P → Cube r),
    (∀ i j, 0 ≤ p i j) ∧ (∀ i, ∑ j, p i j = 1) ∧
    (∀ i j, 0 < p i j →
      (∀ x y : A, idx x = i → idx y = i → x ≤ y → φ i j x ⊆ φ i j y) ∧
      ∀ x : A, idx x = i → ∀ z ∉ A,
        (z ≤ x.val → g z ⊆ φ i j x) ∧ (x.val ≤ z → φ i j x ⊆ g z)) ∧
    ∀ v, (if ∃ z ∉ A, g z = v then (1:ℝ) else 0) +
      (∑ i, ∑ j, p i j * ((univ.filter fun x : A =>
        idx x = i ∧ φ i j x = v).card:ℝ)) ≤ L

theorem menu_iff : Menu idx g L ↔ ∃ w, Feasible idx g w L := by
  constructor
  · rintro ⟨key,J,fj,p,φ,nn,one,valid,cap⟩
    have ex (i : I) (j : J) : ∃ F : P → Cube r,
        0 < p i j → Monotone F ∧ (∀ z, z ∉ A → F z = g z) ∧
        ∀ x : A, idx x = i → F x = φ i j x := by
      by_cases hp : 0 < p i j
      · obtain ⟨F,hF⟩ := (local_iff idx g key i (φ i j)).mp (valid i j hp)
        exact ⟨F,fun _ => hF⟩
      · exact ⟨g,fun h => (hp h).elim⟩
    choose F ok using ex
    let w : I → (P → Cube r) → ℝ := fun i f => ∑ j, if F i j = f then p i j else 0
    refine ⟨w,key,⟨?_,?_⟩,?_,?_⟩
    · exact fun i f => sum_nonneg fun j _ => by split;exact nn _ _;exact le_rfl
    · intro i
      unfold w
      rw [sum_comm]
      simpa using one i
    · intro i f h
      obtain ⟨j,_,he⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
      split at he
      · rename_i eq
        have q := ok i j (lt_of_le_of_ne (nn i j) (Ne.symm he))
        exact eq ▸ And.intro q.1 q.2.1
      · exact (he rfl).elim
    · intro v
      have row (i) : (∑ f, w i f * demand idx i f v) =
          ∑ j, p i j * demand idx i (φ i j) v := by
        simp only [w,sum_mul,ite_mul,zero_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        simp only [sum_ite_eq,mem_univ,ite_true]
        rcases (nn i j).eq_or_lt with e|e
        · rw [←e,zero_mul,zero_mul]
        have he : (univ.filter fun x : A => idx x = i ∧ F i j x = v) =
            (univ.filter fun x : A => idx x = i ∧ φ i j x = v) := by
          refine filter_congr fun x _ => and_congr_right fun hi => ?_
          rw [(ok i j e).2.2 x hi]
        rw [demand,demand,he]
      rw [charge key,load]
      simp only [row]
      exact cap v
  · rintro ⟨w,hf⟩
    refine ⟨hf.key,P → Cube r,_,w,fun _ f => f,hf.prob.1,hf.prob.2,?_,?_⟩
    · intro i f e
      have q := hf.valid i f e
      exact (local_iff idx g hf.key i f).mpr ⟨f,q.1,q.2,fun _ _ => rfl⟩
    · intro v
      rw [← charge hf.key]
      exact hf.bound v

def LocalCost (idx : A → I) (r : ℕ) (c : ℝ) :=
  r ≤ (univ.filter fun z => z ∉ A).card - 1 ∧
  ∃ (g : P → Cube r) (L : ℝ), Menu idx g L ∧ c = 2^r * L

theorem minimum (idx : A → I) :
    IsLeast {c | ∃ r, LocalCost idx r c} (Lambda idx) ∧
    IsLeast {r | LocalCost idx r (Lambda idx)} (rStar idx) := by
  have at_star : LocalCost idx (rStar idx) (Lambda idx) := by
    obtain ⟨le,g,w,L,hf,e⟩ := opt_star idx
    exact ⟨le,g,L,menu_iff.mpr ⟨w,hf⟩,e⟩
  refine ⟨⟨⟨_,at_star⟩,?_⟩,⟨at_star,?_⟩⟩
  · rintro c ⟨r,le,g,L,menu,eq⟩
    obtain ⟨w,hf⟩ := menu_iff.mp menu
    exact Lambda_le idx ⟨r,le,g,w,L,hf,eq⟩
  · rintro r ⟨le,g,L,menu,eq⟩
    obtain ⟨w,hf⟩ := menu_iff.mp menu
    exact rStar_le idx ⟨le,g,w,L,hf,eq⟩

theorem dim_iff : dim P ≤ n ↔
    ∃ f : P → Finset (Fin n), Function.Injective f ∧ Monotone f := by
  constructor
  · intro h
    by_contra he
    exact not_lt_of_ge h (dim_gt_of_no_code he)
  · exact fun h => dim_le (P:=P) (n:=n) h

theorem main_A [Nonempty P] (d : Partition idx h) (hp : 1 ≤ h)
    (len : r ≤ (univ.filter fun z => z ∉ A).card - 1) (q : Menu idx g L) (mp : 1 ≤ m)
    (slack : (m:ℝ) - logb 2 L >
      2^45 * min (m:ℝ) ((h:ℝ)/√(m:ℝ) + (h:ℝ)^2/m)) :
    ∃ f : P → Finset (Fin (r+m)), Function.Injective f ∧ Monotone f := by
  obtain ⟨w,hf⟩ := menu_iff.mp q
  exact Route.theorem_A (partition_iff.mp d) hp len hf mp slack

def band (m s : ℕ) := ∑ i ∈ Icc ((m+3)/4) (m-(m+3)/4-s),
  min (m.choose i) (m.choose (i+s))

theorem main_A_finite (d : Partition idx h) (hp : 1 ≤ h) (q : Menu idx g L)
    (mp : 2^30 ≤ m) (space : 30*(h-1) ≤ m-2*((m+3)/4))
    (cap : L ≤ (1-12/(m:ℝ))*band m (30*(h-1))) : dim P ≤ r+m := by
  obtain ⟨w,hf⟩ := menu_iff.mp q
  exact dim_le (Route.packing idx (partition_iff.mp d) hp hf mp
    (by unfold Route.span Route.edge; omega) cap)

theorem main_A1 [Nonempty P] (d : Partition idx h) (hp : 1 ≤ h) :
    let z := logb 2 (Lambda idx)
    let y := 1 + (z - rStar idx)
    1 ≤ y ∧ ⌈z⌉₊ ≤ dim P ∧
      dim P ≤ ⌈z + (if h = 1 then 0 else 2^47 *
        ((h:ℝ)/√y + min (h:ℝ) ((h:ℝ)^2/y)))⌉₊ := by
  have hd := partition_iff.mp d
  refine ⟨le_add_of_nonneg_right (sub_nonneg.mpr (Route.star_le_log (opt_star idx))),
    Route.log_ceiling idx,?_⟩
  split
  · rename_i e
    subst h
    rw [add_zero]
    exact (Route.independent_exact hd).le
  · exact (Route.corollary_A1 hd (by omega)).2

end

section
variable {r b m h : ℕ}

/-- Recompute the class of counterexamples from the absence of an
injective monotone map, using the strict crossing rule above. -/
def bad (r m h : ℕ) : Set ℝ :=
  {c | ∃ (P I : Type) (_ : PartialOrder P) (_ : Fintype P) (_ : Fintype I)
      (_ : Nonempty P) (A : Set P) (idx : A → I),
    Partition idx h ∧ rStar idx = r ∧
    (¬ ∃ f : P → Finset (Fin (r+m)), Function.Injective f ∧ Monotone f) ∧ c = Lambda idx}

theorem bad_eq : bad r m h = failed r m h := by
  ext c
  simp only [bad,failed,Set.mem_setOf_eq,partition_iff,← dim_iff,not_le]

theorem main_B (hr : 2 ≤ r) (hm : 256 ≤ m) (hh : 4 ≤ h) :
    let scale := min (m:ℝ) ((h:ℝ)/√(m:ℝ)+(h:ℝ)^2/m)
    let frac := min (1:ℝ) ((h:ℝ)/√(m:ℝ))
    (∀ c ∈ bad r m h,
      (r:ℝ)+m-logb 2 c ≤ 2^45*scale ∧ 1-c/2^(r+m) ≤ 2^46*frac) ∧
    (∃ c ∈ bad r m h,
      scale / 2097152 ≤ (r:ℝ)+m-logb 2 c ∧ frac / 4096 ≤ 1-c/2^(r+m)) := by
  rw [bad_eq]
  obtain ⟨u,v⟩ := Route.theorem_B hr hm hh
  obtain ⟨mem,a,b⟩ := LongChains.witness_slacks hr hm hh
  exact ⟨fun _ h => ⟨(gap_le_E h).trans u.2,(fraction_le_Delta h).trans v.2⟩,
    ⟨_,mem,(div_le_iff₀ (by norm_num)).mpr (by rw [mul_comm];exact a),
      (div_le_iff₀ (by norm_num)).mpr (by rw [mul_comm];exact b)⟩⟩

theorem identity (r m h : ℕ) :
    sSup (insert 0 ((fun c => 1-c/(2:ℝ)^(r+m)) '' bad r m h)) =
      1 - (2:ℝ)^(-sSup (insert 0 ((fun c => (r:ℝ)+m-logb 2 c) '' bad r m h))) := by
  rw [bad_eq]
  exact Blocks.delta_eq _ _ _

/-- C is checked using an additive equality, with no natural subtraction. -/
def actual (full : Bool) (r b h : ℕ) : Set ℕ :=
  {d | ∃ (P I : Type) (_ : PartialOrder P) (_ : Fintype P) (_ : Fintype I)
      (_ : Nonempty P) (A : Set P) (idx : A → I),
    Partition idx h ∧ rStar idx = r ∧
    (if full then Lambda idx = (2:ℝ)^(r+b) else ⌈logb 2 (Lambda idx)⌉₊ = r+b) ∧
    dim P = r+b+d}

theorem actual_eq (full : Bool) : actual full r b h = Losses full r b h := by
  ext d
  constructor
  · rintro ⟨P,I,po,fp,fi,ne,A,i,part,star,cap,eq⟩
    cases full
    · obtain ⟨u,l⟩ := (Route.dyadic_iff i _).mp cap
      exact ⟨P,I,po,fp,fi,ne,A,i,partition_iff.mp part,star,u,l,by simp,by omega⟩
    · rw [show d = dim P - (r+b) by omega]
      exact full_loss (partition_iff.mp part) star cap true
  · rintro ⟨P,I,po,fp,fi,ne,A,i,hd,star,u,l,exactly,eq⟩
    have z := (Route.dyadic_iff i _).mpr ⟨u,l⟩
    have e := Route.log_ceiling i
    refine ⟨P,I,po,fp,fi,ne,A,i,partition_iff.mpr hd,star,?_,by omega⟩
    split
    · exact exactly ‹_›
    · exact z

theorem maximum (full : Bool) (r : ℕ) (hb : 2 ≤ b) (hh : 1 ≤ h) :
    IsGreatest (actual full r b h) (worst full r b h) := by
  rw [actual_eq]
  exact ⟨(LargeBlock.two_sided full r hb hh).1,fun _ => le_worst hh⟩

theorem main_C (full : Bool) (hr : 2 ≤ r) (hb : 16 ≤ b) (hh : 4 ≤ h) :
    let H := min h (2^(r+b))
    let s := (1:ℝ) + min (H:ℝ) ((H:ℝ)^2/b)
    ∃ D, IsGreatest (actual full r b h) D ∧
      s/1048577 ≤ (D:ℝ) ∧ (D:ℝ) ≤ 2^48*s := by
  obtain ⟨_,lo,hi⟩ := Route.theorem_C full hr hb hh
  exact ⟨_,maximum full r (by omega) (by omega),
    (div_le_iff₀ (by norm_num)).mpr (by rw [mul_comm];exact lo),hi⟩

theorem one_extra (h : ℕ → ℕ) (hh : ∀ᶠ b in atTop, 4 ≤ h b)
    (small : Tendsto (fun b : ℕ => (h b:ℝ)/√(b:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ b : ℕ in atTop, ∀ r, 2 ≤ r → ∀ full,
      IsGreatest (actual full r b (h b)) 1 := by
  filter_upwards [hh,eventually_ge_atTop 16,small.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/2^47)] with b hp hb s
  intro r hr full
  have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm] at s
  have sm : (2^47*h b)^2 ≤ b := by
    exact_mod_cast (le_sqrt (by positivity) bp.le).mp s.le
  rw [← Route.exact_one full hr hb hp sm]
  exact maximum full r (by omega) (by omega)

theorem leading (full : Bool) (r b h : ℕ → ℕ)
    (hb : ∀ᶠ n in atTop, 2 ≤ b n) (hh : ∀ᶠ n in atTop, 1 ≤ h n)
    (grow : Tendsto (fun n => (min (h n) (2^(r n + b n)):ℕ) / (b n:ℝ)) atTop atTop) :
    Tendsto (fun n => (worst full (r n) (b n) (h n):ℝ) /
      (min (h n) (2^(r n + b n)):ℕ)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨k,ke⟩ := exists_nat_one_div_lt ep
  let q := k+1
  have qp : 1 ≤ q := Nat.succ_pos _
  have qe : 1/(q:ℝ) < ε := by simpa [q] using ke
  let u := max (1024*q^2) (4*q)
  filter_upwards [hb,hh,grow.eventually_ge_atTop (u:ℝ)] with n pb ph g
  let H := effective (r n) (b n) (h n)
  let D := worst full (r n) (b n) (h n)
  have bp : 0 < (b n:ℝ) := Nat.cast_pos.mpr (by omega)
  have big : u * b n ≤ H := by exact_mod_cast (le_div_iff₀ bp).mp g
  have a : 1024*q^2 ≤ H := (le_max_left _ _).trans ((Nat.le_mul_of_pos_right u
    (show 0 < b n by omega)).trans big)
  have c : 4*q*b n ≤ H := (Nat.mul_le_mul_right _ (le_max_right _ _)).trans big
  obtain ⟨v,w⟩ := LargeBlock.leading_one full (r n) pb ph qp a c
  have v' : (q:ℝ)*D ≤ q*(H:ℝ)+H := by exact_mod_cast v
  have w' : (q:ℝ)*H ≤ q*(D:ℝ)+H := by exact_mod_cast w
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr (le_min ph (Nat.one_le_pow _ _ (by decide)))
  have pq : 0 < (q:ℝ) := Nat.cast_pos.mpr qp
  change dist ((D:ℝ)/H) 1 < ε
  apply lt_of_le_of_lt _ qe
  rw [Real.dist_eq,abs_le]
  constructor
  · rw [le_sub_iff_add_le,← neg_div,div_add_one pq.ne',div_le_div_iff₀ pq hp]
    linarith only [w']
  · rw [sub_le_iff_le_add,div_add_one pq.ne',div_le_div_iff₀ hp pq]
    linarith only [v']

end

section
variable {r b m h : ℕ}

theorem ceil_log (n : ℕ) : Nat.clog 2 n = ⌈logb 2 n⌉₊ := by
  simpa using (Real.natCeil_logb_natCast 2 n).symm

/-- Recover the real-log upper bound directly from the colour count.
Replacing the logarithm in the final bound by its ceiling could lose a bit. -/
theorem colour_digits (h b : ℕ) (hp : 1 ≤ h) :
    (Nat.clog 2 (h*(2^b+h)):ℝ) ≤ b + 2*logb 2 h + 2 := by
  let c := h*(2^b+h)
  have cp : 1 ≤ c := by
    unfold c
    exact Nat.mul_pos hp (show 0 < 2^b+h by positivity)
  have cp' : 1 ≤ (c:ℝ) := by exact_mod_cast cp
  have cm : c ≤ 2^(b+1)*h^2 := by
    unfold c
    rw [pow_succ,sq]
    have hi : 1 ≤ 2^b := Nat.one_le_pow _ _ (by decide)
    have e : 2^b+h ≤ 2^b*2*h := by nlinarith
    exact (Nat.mul_le_mul_left h e).trans (le_of_eq (by ring))
  have cm' : (c:ℝ) ≤ (2:ℝ)^(b+1)*(h:ℝ)^2 := by exact_mod_cast cm
  have pe : (0:ℝ) < h := Nat.cast_pos.mpr hp
  have z := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith) cm'
  rw [logb_mul (by positivity) (by positivity),logb_pow,logb_pow,
    show logb 2 2 = 1 from div_self (log_pos (by norm_num : (1:ℝ)<2)).ne'] at z
  push_cast at z
  rw [ceil_log]
  have u := Nat.ceil_lt_add_one (logb_nonneg (by norm_num : (1:ℝ)<2) cp')
  change (⌈logb 2 (c:ℝ)⌉₊:ℝ) ≤ _
  linarith only [u,z]

theorem precise (r : ℕ) (hb : 2 ≤ b) (hh : 1 ≤ h) :
    let H := (min h (2^(r+b)):ℕ)
    (H:ℝ)-b-2*logb 2 H-3 ≤ (worst true r b h:ℝ) ∧
    worst true r b h ≤ worst false r b h ∧
    (worst false r b h:ℝ) ≤ H + 2*logb 2 H + 3 := by
  let H := effective r b h
  have hp : 1 ≤ H := le_min hh (Nat.one_le_pow _ _ (by decide))
  obtain ⟨mem,lo,_⟩ := LargeBlock.two_sided true r hb hh
  refine ⟨?_,?_,?_⟩
  · have l : (H:ℝ) ≤ (worst true r b h:ℝ)+b+2*Nat.clog 2 H+1 := by exact_mod_cast lo
    rw [ceil_log] at l
    have c := Nat.ceil_lt_add_one (logb_nonneg (by norm_num : (1:ℝ)<2)
      (by exact_mod_cast hp : (1:ℝ) ≤ H))
    change (H:ℝ)-b-2*logb 2 H-3 ≤ _
    linarith only [l,c]
  · apply le_worst hh
    obtain ⟨P,I,po,fp,fi,ne,A,i,d,s,u,l,_,eq⟩ := mem
    exact ⟨P,I,po,fp,fi,ne,A,i,d,s,u,l,by simp,eq⟩
  · obtain ⟨P,I,po,fp,fi,ne,A,i,d,s,u,l,_,eq⟩ := (LargeBlock.two_sided false r hb hh).1
    have op := opt_star i
    rw [s] at op
    have dimB := dim_colour i (truncate_size d u) hp op u
    have low := (Route.dyadic_iff i _).mpr ⟨u,l⟩
    have floor := Route.log_ceiling i
    have a : worst false r b h + b ≤ Nat.clog 2 (H*(2^b+H)) + (H+1) := by
      change dim P ≤ r + (Nat.clog 2 (H*(2^b+H)) + (H+1)) at dimB
      omega
    have z : (worst false r b h:ℝ) + b ≤ Nat.clog 2 (H*(2^b+H)) + ((H:ℝ)+1) := by
      exact_mod_cast a
    change _ ≤ (H:ℝ) + 2*logb 2 H + 3
    linarith only [z,colour_digits H b hp]

theorem delta13 (r : ℕ) (hm : Step13.Big m) (hh : 1 ≤ h)
    (hs : 13*(h-1)+2*((m+3)/4) ≤ m) :
    Delta r m h ≤ 13*((h-1:ℕ):ℝ)*m.choose (m/2)/2^m + Step13.remainder m := by
  have ep := hm.loss_pos
  apply Delta_le (by unfold Step13.remainder; positivity)
  rintro _ ⟨P,I,po,fp,fi,ne,A,i,d,s,bad',rfl⟩
  have op := opt_star i
  rw [s] at op
  obtain ⟨_,g,w,L,hf,eq⟩ := op
  have lo : Step13.allowance m h < L :=
    lt_of_not_ge fun e => not_lt_of_ge (Step13.packing i d hh hf hm hs e) bad'
  have z := (Step13.relative (h:=h) hm hs).trans lo.le
  rw [eq,pow_add,mul_div_mul_left _ _ (by positivity : (2:ℝ)^r ≠ 0)]
  rw [sub_le_iff_le_add,add_right_comm,← add_div,← sub_le_iff_le_add,
      le_div_iff₀ (by positivity)]
  linarith only [z]

/-- A simultaneous two-sided estimate with the manuscript's lower
coefficient and the reviewer's improved upper coefficient. -/
theorem small_regime (h : ℕ → ℕ) (hh : ∀ᶠ m in atTop, 4 ≤ h m)
    (small : Tendsto (fun m : ℕ => (h m:ℝ)/√(m:ℝ)) atTop (𝓝 0))
    (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, 2 ≤ r →
      (√(2/π)-ε) * ((h m/2-1:ℕ):ℝ) / √((m+1:ℕ):ℝ) ≤ Delta r m (h m) ∧
      Delta r m (h m) ≤ 13*((h m-1:ℕ):ℝ)*m.choose (m/2)/2^m + ε/√(m:ℝ) := by
  filter_upwards [hh,Step13.big_eventually,LongChains.explicit_lower h hh small ep,
    small.eventually_lt_const (by norm_num : (0:ℝ) < 1/120),
    Step13.remainder_limit.eventually_lt_const ep] with m hp hm lb s rem
  intro r hr
  have mp := hm.mp
  have mn := hm.1
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have sq : √(m:ℝ) ≤ (m:ℝ) := (sqrt_le_left mp.le).mpr (by nlinarith)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm] at s
  have lim : 120*h m < m := by exact_mod_cast s.trans_le sq
  exact ⟨lb r hr,(delta13 r hm (show 1 ≤ h m by omega) (by omega)).trans
    (add_le_add_left ((le_div_iff₀ (by positivity)).mpr rem.le) _)⟩

end


section
open TestRounding
variable {I X J : Type} [Fintype I] [Fintype X] [Fintype J]

/-- Formula (3) on finite products, written as the sum of weights over
the bad outcomes. The expectation is that of the score on the product. -/
theorem tails (p : I → Law X) (f : I → X → ℝ) {B U ε : ℝ}
    (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ B)
    (hm : (joint p).avg (fun s => ∑ i, f i (s i)) ≤ 2*U)
    (hB : 0 < B) (he : 0 < ε) (he' : ε ≤ 1) :
    let μ := (joint p).avg (fun s => ∑ i, f i (s i))
    (∑ s : I → X, if ε * U < |(∑ i, f i (s i)) - μ| then
      (∏ i, (p i).w (s i)) else 0) ≤ 2*exp (-(ε^2*U/(8*B))) := by
  have e : (joint p).avg (fun s => ∑ i, f i (s i)) = mean p f := by
    rw [Law.avg_sum]
    exact sum_congr rfl fun i _ => joint_marginal p i (f i)
  rw [e] at hm
  simp only [e]
  simpa only [Law.prob,Law.avg,score,joint, mul_ite,mul_one,mul_zero] using
    concentration p f hf hm hB he he'

/-- Include dependency degree zero, for which artificially increasing d
would change the numerical hypothesis. -/
theorem avoid (p : I → Law X) (A : J → (I → X) → Prop)
    (s : J → Finset I) (ha : ∀ j, Local (s j) (A j))
    {d : ℕ} (hc : ∀ j, (univ.filter fun k => k ≠ j ∧ ¬Disjoint (s j) (s k)).card ≤ d)
    {b : ℝ} (hb : exp 1 * b * ((d:ℝ)+1) ≤ 1) (hp : ∀ j, (joint p).prob (A j) ≤ b) :
    ∃ x : I → X, (∀ i, 0 < (p i).w (x i)) ∧ ∀ j, ¬ A j x := by
  let N j := univ.filter fun k => k ≠ j ∧ ¬Disjoint (s j) (s k)
  have neigh (j k) (h : k ∉ N j) (e : k ≠ j) : Disjoint (s j) (s k) :=
    by_contra fun z => h (mem_filter.mpr ⟨mem_univ _,e,z⟩)
  by_cases pd : 0 < d
  · exact localLemma p A s ha N neigh pd hc hb hp
  have nil (j) : N j = ∅ := card_eq_zero.mp ((hc j).trans (le_of_not_gt pd) |> Nat.eq_zero_of_le_zero)
  have small : b < 1 := by
    rw [Nat.eq_zero_of_le_zero (le_of_not_gt pd), Nat.cast_zero,zero_add,mul_one] at hb
    by_contra! e
    linarith [add_one_le_exp 1,le_mul_of_one_le_right (exp_pos 1).le e]
  let ok (V : Finset J) := fun x => ∀ j ∈ V, ¬ A j x
  have pos (V : Finset J) : 0 < (joint p).prob (ok V) := by
    induction V using Finset.induction_on with
    | empty => simp [ok,Law.prob]
    | @insert j V hj ih =>
      have loc : Local (s j)ᶜ (ok V) := by
        intro x y eq
        unfold ok
        refine forall_congr' fun k => forall_congr' fun hk => not_congr (ha k x y ?_)
        intro i hi
        have g := neigh j k (by simp [nil]) (fun e => hj (e ▸ hk))
        exact eq i (mem_compl.mpr fun h => disjoint_left.mp g h hi)
      have u := (joint p).prob_diff (A j) (ok V)
      rw [independent p (ha j) loc] at u
      have e : ok (insert j V) = fun x => ¬ A j x ∧ ok V x := by
        funext x
        simp [ok]
      rw [e]
      have low := mul_pos (sub_pos.mpr ((hp j).trans_lt small)) ih
      linarith only [u,low]
  obtain ⟨x,e,k⟩ := (joint p).exists_of_pos (pos univ)
  exact ⟨x,joint_pos e,fun j => k j (mem_univ _)⟩

/-- All support assumptions about the tests are required only on actual edges.
Values of c at absent edges are arbitrary. -/
theorem supported_matching {Y B : Type} [Fintype Y] [Fintype B]
    {m : ℕ} (hm : 8 ≤ m) (l : I → B) (r : Y → B)
    (x : I → Y → ℝ) (c : J → I → Y → ℝ)
    (ls : ∀ b, (univ.filter fun i => l i = b).card ≤ 2^m)
    (rs : ∀ b, (univ.filter fun y => r y = b).card ≤ 2^m)
    (block : ∀ i y, x i y ≠ 0 → l i = r y)
    (hx : ∀ i y, x i y = 0 ∨ (1 / (2:ℝ)^m ≤ x i y ∧ x i y ≤ 1 / (m:ℝ)^24))
    (hl : ∀ i, ∑ y, x i y = 1)
    (hr : ∀ y, ∑ i, x i y ≤ 1 - 4 / (m:ℝ)^2)
    (hc : ∀ t i y, x i y ≠ 0 → c t i y = 0 ∨
      (1 / (2:ℝ)^m ≤ c t i y ∧ c t i y ≤ 1 / (m:ℝ)^24))
    (hs : ∀ i y, x i y ≠ 0 → (univ.filter fun t => c t i y ≠ 0).card ≤ 2^(2*m))
    (hμ : ∀ t, ∑ i, ∑ y, x i y * c t i y ≤ 1) :
    ∃ f : I ↪ Y, (∀ i, 0 < x i (f i) ∧ l i = r (f i)) ∧
      ∀ t, ∑ i, c t i (f i) ≤ (∑ i, ∑ y, x i y * c t i y) + 7 / (m:ℝ)^2 := by
  let C := fun t i y => if x i y = 0 then 0 else c t i y
  have eq t : (∑ i, ∑ y, x i y * C t i y) = ∑ i, ∑ y, x i y * c t i y := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
    by_cases e : x i y = 0 <;> simp [C,e]
  obtain ⟨f,inj,pos,bd⟩ := matching hm l r x C ls rs block hx hl hr
    (fun t i y => by
      by_cases e : x i y = 0
      · exact Or.inl (if_pos e)
      · simpa only [C,if_neg e] using hc t i y e)
    (fun i y => by
      by_cases e : x i y = 0
      · simp [C,e]
      · simpa [C,e] using hs i y e)
    (fun t => (eq t).trans_le (hμ t))
  refine ⟨⟨f,inj⟩,fun i => ⟨pos i,block i _ (pos i).ne'⟩,fun t => ?_⟩
  have a := bd t
  rw [eq] at a
  have e (i) : C t i (f i) = c t i (f i) := if_neg (pos i).ne'
  simp only [e] at a
  exact a

end


section
variable {P I : Type} [PartialOrder P] [Fintype P] [Fintype I]
  {A : Set P} {idx : A → I} {r h m n H : ℕ} {g : P → Cube r} {L : ℝ}

/-- If S is empty the prefix length is forced to zero, including with
empty fibres in the chosen indexing set. -/
theorem no_skeleton (i : ↑(Set.univ : Set P) → I) :
    rStar i = 0 ∧ Lambda i = (Fintype.card P:ℝ) := by
  have le := (opt_star i).1
  refine ⟨by simpa [skeleton] using le,le_antisymm ?_ (sandwich i).1⟩
  let g : P → Cube 0 := fun _ => ∅
  have key : OnSkeleton Set.univ g := by simp [OnSkeleton]
  have ok := pure_feasible i g key (fun _ _ _ => le_rfl) (Fintype.card P:ℝ)
    (fun _ => Nat.cast_le.mpr (card_le_univ _))
  exact Lambda_le i ⟨0,Nat.zero_le _,g,_,_,ok,by simp⟩

/-- Any antichain, even if presented as larger blocks, gets zero loss.
The feasibility implication permits zero suffix bits. -/
theorem antichain [Nonempty P] (d : Partition idx h)
    (ant : ∀ x y : A, x ≤ y → x = y) :
    dim P = ⌈logb 2 (Lambda idx)⌉₊ ∧
    (Menu idx g L → L ≤ (2:ℝ)^m → dim P ≤ r+m) := by
  have hd := partition_iff.mp d
  let j := fun x : A => x
  have dj : Decomposition j 1 := by
    refine ⟨fun _ => card_le_one.mpr ?_,ant,hd.clean⟩
    intro x hx y hy
    simp only [mem_filter] at hx hy
    exact hx.2.trans hy.2.symm
  constructor
  · rw [Lambda_invariant hd.component dj.component]
    exact Route.independent_exact dj
  · intro q cap
    obtain ⟨w,hf⟩ := menu_iff.mp q
    obtain ⟨w',hf'⟩ := hf.regroup hd.component j
    exact dim_le (singleton_pack j dj hf' cap)

/-- Height is bounded separately on each fibre. -/
def HeightBound (i : A → I) (H : ℕ) :=
  ∀ b, ¬∃ f : Fin (H+1) → A, StrictMono f ∧ ∀ k, i (f k) = b

omit [Fintype I] in
theorem height_iff (d : Partition idx h) :
    HeightBound idx H ↔ ¬OrdRanks.HasChain A (H+1) := by
  constructor
  · rintro b ⟨f,s⟩
    exact b (idx (f 0)) ⟨f,s,fun k =>
      ((partition_iff.mp d).component _ _ (s.monotone (Fin.zero_le k))).symm⟩
  · rintro e _ ⟨f,s,_⟩
    exact e ⟨f,s⟩

theorem appendix1 (d : Partition idx h) (q : Menu idx g L)
    (ht : HeightBound idx H) (hm : 8 ≤ m) (hh : 1 ≤ h) :
    let t := ⌈logb 2 ((100*h*m^3:ℕ):ℝ)⌉₊
    t ≤ (m+3)/4 → 2*t*(H-1) ≤ m-2*((m+3)/4) →
    L ≤ (1-3/(m:ℝ))*band m (2*t*(H-1)) → dim P ≤ r+m := by
  rw [← ceil_log]
  intro t fit room cap
  obtain ⟨w,hf⟩ := menu_iff.mp q
  exact HeightRounding.appendix_one idx (partition_iff.mp d) hf ((height_iff d).mp ht)
    hm hh fit (by change 2*t*(H-1)+2*((m+3)/4) ≤ m;omega) cap

theorem appendix2 [Nonempty P] (d : Partition idx h) (q : Menu idx g L)
    (ht : HeightBound idx H) (hm : 2^33 ≤ m) (hp : 1 ≤ H) (hh : H ≤ h)
    (cap : L ≤ 2^m*(1 - 10000*min (h:ℝ) (H*logb 2 (2*(h:ℝ)))/√(m:ℝ))) :
    ∃ f : P → Finset (Fin (r+m)), Function.Injective f ∧ Monotone f := by
  obtain ⟨w,hf⟩ := menu_iff.mp q
  exact dim_iff.mp (HeightRounding.combined idx (partition_iff.mp d) hf
      ((height_iff d).mp ht) hm hp hh cap)

open WideLayers in
theorem appendix3 {N t w : ℕ} (ht : 2 ≤ t) (hw : 2 ≤ w)
    (size : (t-1)*⌈logb 2 (w:ℝ)⌉₊ ≤ N-1) :
    let M := copies N t w
    let Q := Wide t w M
    let i := index t w M
    Partition i (2*t*w) ∧ HeightBound i (2*t) ∧
    OrdRanks.HasChain (extSet t w M) (2*t) ∧
    (skeleton (extSet t w M)).card = 4 ∧
    Lambda i = (Fintype.card Q:ℝ) ∧ N+1 < dim Q := by
  rw [← ceil_log] at size
  obtain ⟨d,hc,k,c,fail⟩ := example_at ht hw size
  have p := partition_iff.mpr d
  refine ⟨p,(height_iff p).mpr hc.2,hc.1,k,?_,dim_gt_of_no_code fail⟩
  change Lambda (index t w (copies N t w)) =
    (Fintype.card (LongChains.V 0 (t*w) (copies N t w) 0 false):ℝ)
  rw [c,LongChains.card_V]
  push_cast
  ring

end


section
open LongChains SymmetricChains
variable {N k M : ℕ}

/-- The precise threshold and copy count in rounding.md §5. -/
def threshold5 (N k : ℕ) := max (3*2^(N-2)) (2^N-2-middle N (k-1))
def count5 (N k : ℕ) := threshold5 N k / k + 1

theorem cut5 (hk : 2 ≤ k) (fit : k ≤ N) (adm : Admits (Original k M) (N+1)) :
    k*M ≤ threshold5 N k := by
  have pn : 0 < N := by omega
  have pk : 0 < k := by omega
  have mx := Nat.mul_le_mul_left k (le_maxRows pk adm)
  unfold threshold5
  by_cases h : k+2 ≤ N
  · exact le_max_of_le_right (by have := (maximum_bounds hk h).2;omega)
  apply le_max_of_le_left
  have u : k*maxRows (N+1) k + middle N (k-1) ≤ 2^N := by
    simpa using max_shift pn (t:=0) pk (by omega)
  have full : middle N (N+1) = 2^N := by
    change ∑ i ∈ ranks N (N+1), N.choose i = 2^N
    rw [show ranks N (N+1) = range (N+1) by ext i;simp [ranks,LongChains.start]]
    exact Nat.sum_range_choose N
  have b := middle_average (N:=N) (d:=k-1) (t:=N+1) (by omega) (by omega) le_rfl
  rw [full] at b
  have c : N+1 ≤ 4*(k-1) := by omega
  have g : (N+1)*2^N ≤ (N+1)*(4*middle N (k-1)) := by
    apply (Nat.mul_le_mul_right _ c).trans
    nlinarith only [b]
  have z := Nat.le_of_mul_le_mul_left g (by omega)
  have p : 2^N = 4*2^(N-2) := by
    calc
      _ = 2^(2+(N-2)) := congrArg (2^·) (by omega)
      _ = _ := by rw [pow_add];norm_num
  omega

theorem fail5 (hk : 2 ≤ k) (fit : k ≤ N) :
    N+1 < dim (Original k (count5 N k)) :=
  dim_gt_of_no_code fun f => not_lt_of_ge (cut5 hk fit f)
    (Nat.lt_mul_div_succ _ (by omega : 0 < k))

/-- Width two has the same gap as a chain of 2k points. Doubling the
copy count at width two reaches or exceeds the count in §5. -/
theorem low5 (N : ℕ) (hk : 2 ≤ k) :
    WideLayers.normalized N k 2 ≤ scaledSlack N k (count5 N k) := by
  have a : WideLayers.gap k 2 = k-1 := by
    rw [WideLayers.gap,show Nat.clog 2 2 = 1 by simp,mul_one]
  have e : WideLayers.threshold N k 2 = threshold5 N k := by
    rw [WideLayers.threshold,a]; rfl
  have hi : threshold5 N k < k*2*WideLayers.copies N k 2 := by
    rw [WideLayers.copies,e]
    exact Nat.lt_mul_div_succ _ (by omega)
  have b : count5 N k ≤ 2*WideLayers.copies N k 2 := by
    rw [mul_assoc] at hi
    exact (Nat.div_lt_iff_lt_mul (show 0 < k by omega)).mpr (by rw [mul_comm];exact hi)
  have b' : (count5 N k:ℝ) ≤ 2*WideLayers.copies N k 2 := by exact_mod_cast b
  rw [WideLayers.normalized,a,scaledSlack]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [WideLayers.slack,WideLayers.lambda,slack,Nat.cast_ofNat]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left b' (by positivity : (0:ℝ) ≤ 2*k)]

theorem high5 (N : ℕ) (hk : 2 ≤ k) :
    scaledSlack N k (count5 N k) ≤ scaled N := by
  have c : threshold5 N k < k*count5 N k := Nat.lt_mul_div_succ _ (by omega)
  have z := le_max_right (3*2^(N-2)) (2^N-2-middle N (k-1))
  change _ ≤ threshold5 N k at z
  have u : middle N (k-1) ≤ (k-1)*width N := calc
    _ ≤ ∑ _j ∈ ranks N (k-1), width N := sum_le_sum (fun _ _ => Nat.choose_le_middle _ _)
    _ = _ := by simp [ranks_card]
  have t : (2:ℝ)^N ≤ k*(count5 N k:ℝ)+2+((k-1:ℕ):ℝ)*width N := by
    exact_mod_cast (show 2^N ≤ k*count5 N k+2+(k-1)*width N by omega)
  have p : 0 < ((k-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have bound : slack N k (count5 N k) ≤ ((k-1:ℕ):ℝ)*ratio N := by
    rw [slack,pow_succ,ratio,←mul_div_assoc,sub_le_comm,sub_div' (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right t (by positivity : (0:ℝ) ≤ 2^N)]
  rw [scaledSlack,div_le_iff₀ p,scaled]
  exact (mul_le_mul_of_nonneg_right bound (sqrt_nonneg _)).trans (le_of_eq (by ring))

theorem limit5 (K : ℕ → ℕ) (slow : Slow K) :
    Tendsto (fun N =>
      (1 - Lambda (index 0 (K N) (count5 N (K N)) 0 false) / (2:ℝ)^(N+1)) *
        √((N:ℝ)+1) / ((K N-1:ℕ):ℝ)) atTop (𝓝 (√(2/π))) := by
  have a : Tendsto (fun N => (WideLayers.gap (K N) 2:ℝ)/√(N:ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds slow.2
    · exact Eventually.of_forall fun _ => by positivity
    · refine Eventually.of_forall fun N => div_le_div_of_nonneg_right ?_ (by positivity)
      rw [WideLayers.gap,show Nat.clog 2 2 = 1 by simp,mul_one]
      exact_mod_cast Nat.sub_le _ _
  have l := WideLayers.asymptotic K (fun _ => 2) slow.1 (Eventually.of_forall fun _ => le_rfl) a
  simp only [original_lambda]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l middle_limit
    (slow.1.mono fun N h => low5 N h) (slow.1.mono fun N h => high5 N h)

end

#print axioms MainAudit.partition_iff
#print axioms MainAudit.charge
#print axioms MainAudit.menu_iff
#print axioms MainAudit.minimum
#print axioms MainAudit.dim_iff
#print axioms MainAudit.main_A
#print axioms MainAudit.main_A_finite
#print axioms MainAudit.main_A1
#print axioms MainAudit.bad_eq
#print axioms MainAudit.main_B
#print axioms MainAudit.identity
#print axioms MainAudit.actual_eq
#print axioms MainAudit.maximum
#print axioms MainAudit.main_C
#print axioms MainAudit.one_extra
#print axioms MainAudit.leading
#print axioms MainAudit.ceil_log
#print axioms MainAudit.colour_digits
#print axioms MainAudit.precise
#print axioms MainAudit.delta13
#print axioms MainAudit.small_regime
#print axioms MainAudit.tails
#print axioms MainAudit.avoid
#print axioms MainAudit.supported_matching
#print axioms MainAudit.no_skeleton
#print axioms MainAudit.antichain
#print axioms MainAudit.height_iff
#print axioms MainAudit.appendix1
#print axioms MainAudit.appendix2
#print axioms MainAudit.appendix3
#print axioms MainAudit.cut5
#print axioms MainAudit.fail5
#print axioms MainAudit.low5
#print axioms MainAudit.high5
#print axioms MainAudit.limit5
#print axioms WideLayers.appendix_three
#print axioms WideLayers.polynomial_regime
#print axioms Step13.optimized
#print axioms HeightRounding.appendix_one_rate
#print axioms HeightRounding.appendix_two
#print axioms TestRounding.matching
#print axioms Blocks.rStar_invariant
#print axioms Blocks.Lambda_invariant
#print axioms Route.sharp_upper
#print axioms LongChains.explicit_lower

end MainAudit
end
