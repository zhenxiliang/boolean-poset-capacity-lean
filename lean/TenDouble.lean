import TenTwoLP
import TenJump

/-! A two-sided Boolean packing by double counting and induction. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Boxes
set_option maxHeartbeats 1300000

variable {l u b n M : ℕ}

def level (n k : ℕ) : Finset (Cube n) := univ.powersetCard k
@[simp] theorem at_level {x : Cube n} : x ∈ level n l ↔ x.card=l := by
  simp [level,mem_powersetCard]
@[simp] theorem size_level : (level n l).card = n.choose l := by simp [level]

theorem count_covers {X : Cube n} (e : X.card = u) (up : u ≤ l) :
    ((level n l).filter (fun C => X ⊆ C)).card = (n-u).choose (l-u) := by
  have h := Route.interval_count X univ (subset_univ _) (show X.card ≤ l by omega)
  rw [card_univ,Fintype.card_fin,e] at h
  convert h using 2
  ext C
  simp [and_comm]

def usedAt (T : Finset (Cube n)) (C : Cube n) := (T.filter fun X => X ⊆ C).card

theorem incidences {T : Finset (Cube n)} (te : ∀ X ∈ T, X.card=u) (le : u ≤ l) :
    ∑ C ∈ level n l, usedAt T C = T.card * (n-u).choose (l-u) := by
  simp only [usedAt,card_filter]
  rw [sum_comm]
  simp only [← card_filter]
  calc
    _ = ∑ _X ∈ T, (n-u).choose (l-u) :=
      sum_congr rfl (fun X hx => count_covers (te X hx) le)
    _ = _ := by simp

theorem flip_sum (g : Cube (2*l) → ℕ) :
    ∑ C ∈ level (2*l) l, g Cᶜ = ∑ C ∈ level (2*l) l, g C := by
  have f (C : Cube (2*l)) (e : C ∈ level (2*l) l) : Cᶜ ∈ level (2*l) l := by
    rw [at_level,card_compl,Fintype.card_fin,at_level.mp e]
    omega
  apply sum_bij (fun C _ => Cᶜ) f
  · exact fun _ _ _ _ e => compl_injective e
  · exact fun C h => ⟨Cᶜ,f C h,compl_compl C⟩
  · intros; rfl

theorem centre (A B : Finset (Cube (2*l))) (a : ∀ X ∈ A, X.card=u)
    (b' : ∀ X ∈ B, X.card=u) (le : u ≤ l)
    (space : 2*(A.card + B.card) < (2*l).choose u) :
    ∃ C ∈ level (2*l) l, 2*(usedAt A C + usedAt B Cᶜ) < l.choose u := by
  by_contra! e
  have lower := sum_le_sum (s:=level (2*l) l) e
  rw [sum_const,smul_eq_mul,size_level,← mul_sum,sum_add_distrib,flip_sum (usedAt B),
    incidences a le,incidences b' le,Nat.choose_mul (by omega) le] at lower
  have cmp := Nat.mul_lt_mul_of_pos_right space
    (Nat.choose_pos (by omega : l-u ≤ 2*l-u))
  nlinarith

theorem fresh {T : Finset (Cube (2*l))} {C : Cube (2*l)}
    (ct : C.card=l) (te : ∀ X ∈ T, X.card=u)
    (le : 2*usedAt T C < l.choose u) (room : 2*b ≤ l.choose u) :
    ∃ g : Fin b → Cube (2*l), Function.Injective g ∧
      ∀ j, g j ⊆ C ∧ (g j).card = u ∧ g j ∉ T := by
  let U := C.powersetCard u \ T
  have a : (T ∩ C.powersetCard u).card = usedAt T C := by
    unfold usedAt
    congr 1
    ext X
    by_cases e : X ∈ T
    · simp [mem_powersetCard,e,te X e]
    simp [e]
  have left := card_sdiff_add_card_inter (C.powersetCard u) T
  rw [inter_comm,a,card_powersetCard,ct] at left
  have p : Fintype.card (Fin b) ≤ Fintype.card U := by
    rw [Fintype.card_fin,Fintype.card_coe]
    unfold U;omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le p
  refine ⟨fun i => (g i).val,Subtype.val_injective.comp g.injective,fun i => ?_⟩
  obtain ⟨a,c⟩ := mem_sdiff.mp (g i).property
  exact ⟨(mem_powersetCard.mp a).1,(mem_powersetCard.mp a).2,c⟩

abbrev TileMap (M b n : ℕ) := Fin M → Fin b → Cube n

structure Two (l u b M : ℕ) where
  bot : TileMap M b (2*l)
  top : TileMap M b (2*l)
  small : ∀ i j, (bot i j).card = u
  other : ∀ i j, (top i j).card = u
  inj : Function.Injective (Function.uncurry bot)
  uniq : Function.Injective (Function.uncurry top)
  cross : ∀ i j k, bot i j ⊆ (top i k)ᶜ

def ran (g : TileMap M b n) := univ.image (Function.uncurry g)
theorem ran_size (g : TileMap M b n) : (ran g).card ≤ M*b := by
  simpa using (card_image_le (f:=Function.uncurry g) (s:=univ))
theorem ran_card {g : TileMap M b n} (c : ∀ i j, (g i j).card = u) :
    ∀ X ∈ ran g, X.card = u := by
  intro X h;obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp h;exact c _ _

theorem add_inj {g : TileMap M b n} (ig : Function.Injective (Function.uncurry g))
    {f : Fin b → Cube n} (inf : Function.Injective f) (fresh' : ∀ i, f i ∉ ran g) :
    Function.Injective (Function.uncurry (Fin.cons f g : TileMap (M+1) b n)) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ e
  induction x using Fin.cases <;> induction y using Fin.cases <;>
    simp only [Function.uncurry_apply_pair,Fin.cons_zero,Fin.cons_succ] at e
  · rw [inf e]
  · exact (fresh' i (mem_image.mpr ⟨(_,j),mem_univ _,e.symm⟩)).elim
  · exact (fresh' j (mem_image.mpr ⟨(_,i),mem_univ _,e⟩)).elim
  · have t := ig (a₁:=(_,i)) (a₂:=(_,j)) e
    simp only [Prod.mk.injEq] at t
    rw [t.1,t.2]

theorem place (le : u ≤ l) (room : 2*b ≤ l.choose u) (pb : 1 ≤ b)
    (cap : M*(4*b) ≤ (2*l).choose u) : Nonempty (Two l u b M) := by
  induction M with
  | zero =>
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun {i} => Fin.elim0 i.1,fun {i} => Fin.elim0 i.1,fun i => Fin.elim0 i⟩
  | succ M ih =>
    rw [Nat.succ_mul] at cap
    obtain ⟨p⟩ := ih (by omega)
    obtain ⟨C,hC,sm⟩ := centre _ _ (ran_card p.small) (ran_card p.other) le
      (by have := ran_size p.bot;have := ran_size p.top;nlinarith)
    have c := at_level.mp hC
    have c' : Cᶜ.card = l := by rw [card_compl,Fintype.card_fin,c];omega
    obtain ⟨f,fi,fe⟩ := fresh c (ran_card p.small) (by omega) room
    obtain ⟨g,gi,ge⟩ := fresh c' (ran_card p.other) (by omega) room
    refine ⟨Fin.cons f p.bot,Fin.cons g p.top,?_,?_,add_inj p.inj fi (fun i => (fe i).2.2),
      add_inj p.uniq gi (fun i => (ge i).2.2),?_⟩
    · intro i j
      induction i using Fin.cases <;> simp [p.small,(fe _).2.1]
    · intro i j
      induction i using Fin.cases <;> simp [p.other,(ge _).2.1]
    · intro i j k
      induction i using Fin.cases
      · simp only [Fin.cons_zero]
        apply (fe j).1.trans
        exact (compl_compl C) ▸ (compl_subset_compl.mpr (ge k).1)
      · simp only [Fin.cons_succ];exact p.cross _ _ _
end Boxes
