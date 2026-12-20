/-!
# A universe of sets

Well-founded sets, as Aczel builds them: a set is a family of sets indexed
by a type, two sets the same when each member of one is a member of the
other. It is the ground the models of TLAPS's object logic are built on
(`Manyanlib/Ref/Spec/Models.lean`); nothing here is trusted.

`range f` collects the values of a function on any type, and every set is
one (`mem_iff`): each construction below is a `range`.
-/
namespace Manyanlib.Ref.Spec

inductive PSet : Type 1
  | mk (α : Type) (A : α → PSet)

namespace PSet

def Equiv : PSet → PSet → Prop
  | mk _ A, mk _ B => (∀ a, ∃ b, Equiv (A a) (B b)) ∧ (∀ b, ∃ a, Equiv (A a) (B b))

theorem Equiv.refl : ∀ x, Equiv x x
  | mk _ A => ⟨fun a => ⟨a, Equiv.refl (A a)⟩, fun a => ⟨a, Equiv.refl (A a)⟩⟩

theorem Equiv.euc {x y z : PSet} : Equiv x y → Equiv z y → Equiv x z := by
  induction x generalizing y z with
  | mk α A ih =>
    cases y with
    | mk β B =>
      cases z with
      | mk γ C =>
        intro ⟨ab, ba⟩ ⟨cb, bc⟩
        refine ⟨fun a => ?_, fun c => ?_⟩
        · obtain ⟨b, h⟩ := ab a
          obtain ⟨c, h'⟩ := bc b
          exact ⟨c, ih a h h'⟩
        · obtain ⟨b, h⟩ := cb c
          obtain ⟨a, h'⟩ := ba b
          exact ⟨a, ih a h' h⟩

theorem Equiv.symm {x y : PSet} (h : Equiv x y) : Equiv y x := (Equiv.refl y).euc h
theorem Equiv.trans {x y z : PSet} (h : Equiv x y) (h' : Equiv y z) : Equiv x z := h.euc h'.symm

def Typ : PSet → Type | mk α _ => α
def Func : (x : PSet) → x.Typ → PSet | mk _ A => A

instance setoid : Setoid PSet := ⟨Equiv, ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩⟩

/-- `x` is a member of `y`. -/
def Mem (x : PSet) : PSet → Prop
  | mk _ B => ∃ b, Equiv x (B b)

theorem Mem.congr {x x' y y' : PSet} (hx : Equiv x x') (hy : Equiv y y') : Mem x y → Mem x' y' := by
  cases y with
  | mk β B =>
    cases y' with
    | mk γ C =>
      intro ⟨b, h⟩
      obtain ⟨c, h'⟩ := hy.1 b
      exact ⟨c, hx.symm.trans (h.trans h')⟩

end PSet

def ZFSet : Type 1 := Quotient PSet.setoid

namespace ZFSet

def mk (x : PSet) : ZFSet := Quotient.mk _ x

def Mem : ZFSet → ZFSet → Prop :=
  Quotient.lift₂ PSet.Mem fun _ _ _ _ hx hy =>
    propext ⟨PSet.Mem.congr hx hy, PSet.Mem.congr hx.symm hy.symm⟩

infix:50 " ∈ " => Mem

noncomputable def out (x : ZFSet) : PSet := Classical.choose (Quotient.exists_rep x)
theorem mk_out (x : ZFSet) : mk x.out = x := Classical.choose_spec (Quotient.exists_rep x)

theorem mem_mk {z : ZFSet} {α : Type} {A : α → PSet} : z ∈ mk (.mk α A) ↔ ∃ a, z = mk (A a) := by
  induction z using Quotient.inductionOn with
  | h z => exact ⟨fun ⟨a, h⟩ => ⟨a, Quotient.sound h⟩, fun ⟨a, h⟩ => ⟨a, Quotient.exact h⟩⟩

/-- The set of the values of `f`. -/
noncomputable def range {α : Type} (f : α → ZFSet) : ZFSet := mk (.mk α fun a => (f a).out)

theorem mem_range {α : Type} {f : α → ZFSet} {z : ZFSet} : z ∈ range f ↔ ∃ a, z = f a := by
  unfold range; rw [mem_mk]; simp only [mk_out]

/-- The members of `x`, indexed. -/
def Idx (x : ZFSet) : Type := x.out.Typ
noncomputable def at_ (x : ZFSet) (i : x.Idx) : ZFSet := mk (x.out.Func i)

theorem mem_iff {z x : ZFSet} : z ∈ x ↔ ∃ i, z = x.at_ i := by
  have : ∀ p : PSet, z ∈ mk p ↔ ∃ i, z = mk (p.Func i) := fun p => by cases p; exact mem_mk
  conv => lhs; rw [← mk_out x]
  exact this x.out

/-- Extensionality. -/
theorem ext {x y : ZFSet} (h : ∀ z, z ∈ x ↔ z ∈ y) : x = y := by
  induction x using Quotient.inductionOn with
  | h x =>
  induction y using Quotient.inductionOn with
  | h y =>
  cases x with
  | mk α A =>
    cases y with
    | mk β B =>
      apply Quotient.sound
      refine ⟨fun a => ?_, fun b => ?_⟩
      · obtain ⟨b, hb⟩ := mem_mk.1 ((h (mk (A a))).1 (mem_mk.2 ⟨a, rfl⟩))
        exact ⟨b, Quotient.exact hb⟩
      · obtain ⟨a, ha⟩ := mem_mk.1 ((h (mk (B b))).2 (mem_mk.2 ⟨b, rfl⟩))
        exact ⟨a, Quotient.exact ha.symm⟩

/-- Membership is well-founded. -/
theorem mem_wf : WellFounded Mem := by
  refine ⟨fun x => ?_⟩
  induction x using Quotient.inductionOn with
  | h x =>
    induction x with
    | mk α A ih =>
      exact ⟨_, fun z hz => by obtain ⟨a, rfl⟩ := mem_mk.1 hz; exact ih a⟩

theorem foundation (A : ZFSet) : (∀ z, ¬ z ∈ A) ∨ ∃ x, x ∈ A ∧ ∀ y, y ∈ x → ¬ y ∈ A := by
  refine Classical.byContradiction fun h => ?_
  have hmin : ∀ x, x ∈ A → ∃ y, y ∈ x ∧ y ∈ A := fun x hx =>
    Classical.byContradiction fun hn => h (.inr ⟨x, hx, fun y hy hyA => hn ⟨y, hy, hyA⟩⟩)
  have : ∀ x, ¬ x ∈ A := fun x => mem_wf.induction (C := fun x => ¬ x ∈ A) x fun x ih hx =>
    let ⟨y, hy, hyA⟩ := hmin x hx; ih y hy hyA
  exact h (.inl this)

/-! ## The constructions -/

noncomputable def empty : ZFSet := range (α := Empty) nofun
noncomputable def sUnion (x : ZFSet) : ZFSet := range fun p : (Σ i : x.Idx, (x.at_ i).Idx) => (x.at_ p.1).at_ p.2
noncomputable def powerset (x : ZFSet) : ZFSet := range fun p : x.Idx → Prop => range fun i : {i // p i} => x.at_ i.1
noncomputable def sep (x : ZFSet) (P : ZFSet → Prop) : ZFSet := range fun i : {i // P (x.at_ i)} => x.at_ i.1
noncomputable def image (x : ZFSet) (f : ZFSet → ZFSet) : ZFSet := range fun i => f (x.at_ i)
noncomputable def pair (a b : ZFSet) : ZFSet := range fun c : Bool => if c then a else b
noncomputable def single (a : ZFSet) : ZFSet := range fun _ : Unit => a
noncomputable def union (a b : ZFSet) : ZFSet := sUnion (pair a b)
noncomputable def succ (x : ZFSet) : ZFSet := union (single x) x
noncomputable def ofNat : Nat → ZFSet
  | 0 => empty
  | n + 1 => succ (ofNat n)
noncomputable def omega : ZFSet := range ofNat

theorem not_mem_empty (z : ZFSet) : ¬ z ∈ empty := by
  unfold empty; rw [mem_range]; exact fun ⟨a, _⟩ => nomatch a

theorem mem_sUnion {z x : ZFSet} : z ∈ sUnion x ↔ ∃ y, y ∈ x ∧ z ∈ y := by
  unfold sUnion; rw [mem_range]
  constructor
  · intro ⟨⟨i, j⟩, h⟩; exact ⟨x.at_ i, mem_iff.2 ⟨i, rfl⟩, mem_iff.2 ⟨j, h⟩⟩
  · intro ⟨y, hy, hz⟩
    obtain ⟨i, rfl⟩ := mem_iff.1 hy
    obtain ⟨j, rfl⟩ := mem_iff.1 hz
    exact ⟨⟨i, j⟩, rfl⟩

theorem mem_powerset {z x : ZFSet} : z ∈ powerset x ↔ ∀ y, y ∈ z → y ∈ x := by
  unfold powerset; rw [mem_range]
  constructor
  · intro ⟨p, h⟩ y hy
    rw [h, mem_range] at hy
    obtain ⟨i, rfl⟩ := hy
    exact mem_iff.2 ⟨i.1, rfl⟩
  · intro h
    refine ⟨fun i => x.at_ i ∈ z, ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · obtain ⟨i, rfl⟩ := mem_iff.1 (h y hy)
      exact mem_range.2 ⟨⟨i, hy⟩, rfl⟩
    · obtain ⟨i, rfl⟩ := mem_range.1 hy
      exact i.2

theorem mem_sep {z x : ZFSet} {P : ZFSet → Prop} : z ∈ sep x P ↔ z ∈ x ∧ P z := by
  unfold sep; rw [mem_range]
  constructor
  · intro ⟨i, h⟩; subst h; exact ⟨mem_iff.2 ⟨i.1, rfl⟩, i.2⟩
  · intro ⟨hz, hp⟩
    obtain ⟨i, rfl⟩ := mem_iff.1 hz
    exact ⟨⟨i, hp⟩, rfl⟩

theorem mem_image {z x : ZFSet} {f : ZFSet → ZFSet} : z ∈ image x f ↔ ∃ y, y ∈ x ∧ z = f y := by
  unfold image; rw [mem_range]
  constructor
  · intro ⟨i, h⟩; exact ⟨_, mem_iff.2 ⟨i, rfl⟩, h⟩
  · intro ⟨y, hy, h⟩
    obtain ⟨i, rfl⟩ := mem_iff.1 hy
    exact ⟨i, h⟩

theorem mem_pair {z a b : ZFSet} : z ∈ pair a b ↔ z = a ∨ z = b := by
  unfold pair; rw [mem_range]
  constructor
  · intro ⟨c, h⟩; cases c <;> simp_all
  · intro h; cases h with
    | inl h => exact ⟨true, by simp [h]⟩
    | inr h => exact ⟨false, by simp [h]⟩

theorem mem_single {z a : ZFSet} : z ∈ single a ↔ z = a := by
  unfold single; rw [mem_range]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

theorem mem_union {z a b : ZFSet} : z ∈ union a b ↔ z ∈ a ∨ z ∈ b := by
  unfold union; rw [mem_sUnion]
  constructor
  · intro ⟨y, hy, hz⟩
    rcases mem_pair.1 hy with rfl | rfl
    · exact .inl hz
    · exact .inr hz
  · intro h; rcases h with h | h
    · exact ⟨a, mem_pair.2 (.inl rfl), h⟩
    · exact ⟨b, mem_pair.2 (.inr rfl), h⟩

theorem mem_omega {z : ZFSet} : z ∈ omega ↔ ∃ n, z = ofNat n := mem_range

/-! ## Ordered pairs, as Kuratowski has them -/

noncomputable def kpair (a b : ZFSet) : ZFSet := pair (single a) (pair a b)

theorem single_eq_pair {a b c : ZFSet} (h : single a = pair b c) : a = b ∧ a = c :=
  ⟨(mem_single.1 (h ▸ mem_pair.2 (.inl rfl))).symm, (mem_single.1 (h ▸ mem_pair.2 (.inr rfl))).symm⟩

theorem pair_eq {a b c d : ZFSet} (h : pair a b = pair c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha := mem_pair.1 (h ▸ mem_pair.2 (.inl rfl) : a ∈ pair c d)
  have hb := mem_pair.1 (h ▸ mem_pair.2 (.inr rfl) : b ∈ pair c d)
  have hc := mem_pair.1 (h.symm ▸ mem_pair.2 (.inl rfl) : c ∈ pair a b)
  have hd := mem_pair.1 (h.symm ▸ mem_pair.2 (.inr rfl) : d ∈ pair a b)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

theorem kpair_inj {a b c d : ZFSet} (h : kpair a b = kpair c d) : a = c ∧ b = d := by
  unfold kpair at h
  rcases pair_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hac : a = c := mem_single.1 (h1 ▸ mem_single.2 rfl)
    subst hac
    rcases pair_eq h2 with ⟨_, h⟩ | ⟨h, h'⟩
    · exact ⟨rfl, h⟩
    · subst h; exact ⟨rfl, h'⟩
  · obtain ⟨rfl, rfl⟩ := single_eq_pair h1
    exact ⟨rfl, mem_single.1 (h2 ▸ mem_pair.2 (.inr rfl))⟩

end ZFSet
end Manyanlib.Ref.Spec
