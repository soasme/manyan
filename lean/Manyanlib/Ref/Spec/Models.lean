import Manyanlib.Ref.Spec.Facts
import Manyanlib.Ref.Spec.ZF

/-!
# A model of TLAPS's object logic

Sets as `Manyanlib/Ref/Spec/ZF.lean` builds them: `TRUE` is `{{}}`, `FALSE` is `{}`,
functions are sets of ordered pairs, `CHOOSE` is Lean's choice. It shows the
axioms of `Manyanlib/Ref/Spec/Logic.lean` consistent: a proof of `False` from them
would be one in Lean.
-/
namespace Manyanlib.Ref.Spec
open ZFSet

noncomputable section
open Classical

namespace ZFModel

def T : ZFSet := single empty
def bool (p : Prop) : ZFSet := if p then T else empty

theorem empty_ne_T : empty ≠ T := fun h => by
  have : empty ∈ T := mem_single.2 rfl
  rw [← h] at this; exact not_mem_empty _ this

theorem bool_eq_T {p : Prop} : bool p = T ↔ p := by
  unfold bool; by_cases h : p <;> simp [h, empty_ne_T]

instance : Nonempty ZFSet := ⟨empty⟩

def Fcn (S : ZFSet) (e : ZFSet → ZFSet) : ZFSet := image S fun x => kpair x (e x)
def DOMAIN (f : ZFSet) : ZFSet := sep (sUnion (sUnion f)) fun x => ∃ y, kpair x y ∈ f
def fapply (f x : ZFSet) : ZFSet := epsilon fun y => kpair x y ∈ f
def FuncSet (S T' : ZFSet) : ZFSet := sep (powerset (powerset (powerset (union S T')))) fun f =>
  f = Fcn (DOMAIN f) (fapply f) ∧ DOMAIN f = S ∧ ∀ x, x ∈ S → fapply f x ∈ T'

/-- The model, arithmetic aside. -/
def base : Model ZFSet where
  eq a b := bool (a = b)
  TRUE := T
  FALSE := empty
  cond A t e := if A = T then t else e
  Choice P := epsilon fun x => P x = T
  refl _ := bool_eq_T.2 rfl
  eq_reflection _ _ := bool_eq_T.1
  falseE := empty_ne_T
  condI _ _ _ := ⟨fun h => by simp [h], fun h => by simp [h]⟩
  eqBoolean a b h := by unfold bool at *; split <;> simp_all
  chooseI P t h := epsilon_spec (p := fun x => P x = T) ⟨t, h⟩
  mem a S := bool (a ∈ S)
  emptyset := empty
  SUBSET := powerset
  UNION := sUnion
  subsetOf S P := sep S fun y => P y = T
  setOfAll := image
  infinity := omega
  Fcn := Fcn
  DOMAIN := DOMAIN
  fapply := fapply
  FuncSet := FuncSet
  addint _ _ := empty
  multint _ _ := empty
  leq _ _ := empty
  div _ _ := empty

/-! Arithmetic, by the conditional definitions, each in terms of the last. -/
def withAdd : Model ZFSet := { base with addint := fun a b => base.fapply (base.pr_addint a) b }
def withMult : Model ZFSet := { withAdd with multint := fun a b => withAdd.fapply (withAdd.pr_multint a) b }
def withLeq : Model ZFSet := { withMult with leq := fun a b => withMult.mem (withMult.subint b a) withMult.Nat }
def model : Model ZFSet := { withLeq with
  div := fun a b => withLeq.bChoose withLeq.Int fun q =>
    withLeq.bEx (withLeq.intvl withLeq.zero (withLeq.subint b withLeq.one)) fun r =>
      withLeq.eq a (withLeq.addint (withLeq.multint b q) r) }

theorem holds_mem {a S : ZFSet} : model.holds (model.mem a S) ↔ a ∈ S := bool_eq_T

/-! ## Functions as sets of pairs -/

theorem mem_Fcn {p S : ZFSet} {e : ZFSet → ZFSet} : p ∈ Fcn S e ↔ ∃ x, x ∈ S ∧ p = kpair x (e x) := mem_image

theorem kpair_mem_Fcn {x y S : ZFSet} {e : ZFSet → ZFSet} : kpair x y ∈ Fcn S e ↔ x ∈ S ∧ y = e x := by
  rw [mem_Fcn]
  constructor
  · intro ⟨x', hx, h⟩
    obtain ⟨rfl, rfl⟩ := kpair_inj h
    exact ⟨hx, rfl⟩
  · intro ⟨hx, h⟩; exact ⟨x, hx, h ▸ rfl⟩

theorem DOMAIN_Fcn (S : ZFSet) (e : ZFSet → ZFSet) : DOMAIN (Fcn S e) = S := by
  apply ext; intro x
  unfold DOMAIN; rw [mem_sep]
  constructor
  · intro ⟨_, y, h⟩; exact (kpair_mem_Fcn.1 h).1
  · intro hx
    refine ⟨mem_sUnion.2 ⟨single x, mem_sUnion.2 ⟨kpair x (e x), ?_, ?_⟩, mem_single.2 rfl⟩, e x, ?_⟩
    · exact kpair_mem_Fcn.2 ⟨hx, rfl⟩
    · exact mem_pair.2 (.inl rfl)
    · exact kpair_mem_Fcn.2 ⟨hx, rfl⟩

theorem fapply_Fcn {v S : ZFSet} {e : ZFSet → ZFSet} (hv : v ∈ S) : fapply (Fcn S e) v = e v :=
  (kpair_mem_Fcn.1 (epsilon_spec (p := fun y => kpair v y ∈ Fcn S e) ⟨e v, kpair_mem_Fcn.2 ⟨hv, rfl⟩⟩)).2

theorem Fcn_congr {S : ZFSet} {e e' : ZFSet → ZFSet} (h : ∀ x, x ∈ S → e x = e' x) : Fcn S e = Fcn S e' := by
  apply ext; intro p; rw [mem_Fcn, mem_Fcn]
  exact ⟨fun ⟨x, hx, hp⟩ => ⟨x, hx, h x hx ▸ hp⟩, fun ⟨x, hx, hp⟩ => ⟨x, hx, (h x hx).symm ▸ hp⟩⟩

theorem mem_FuncSet {f S T' : ZFSet} :
    f ∈ FuncSet S T' ↔ f = Fcn (DOMAIN f) (fapply f) ∧ DOMAIN f = S ∧ ∀ x, x ∈ S → fapply f x ∈ T' := by
  unfold FuncSet; rw [mem_sep]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨hf, hd, hT⟩ := h
  rw [hd] at hf
  rw [mem_powerset]; intro p hp
  rw [hf, mem_Fcn] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  rw [mem_powerset]; intro q hq
  rw [mem_powerset]; intro z hz
  rw [mem_union]
  rcases mem_pair.1 hq with rfl | rfl
  · exact .inl (mem_single.1 hz ▸ hx)
  · rcases mem_pair.1 hz with rfl | rfl
    · exact .inl hx
    · exact .inr (hT _ hx)

/-! ## The defined operators of sets -/

theorem mem_upair {z a b : ZFSet} : z ∈ model.upair a b ↔ z = a ∨ z = b := by
  show z ∈ image (powerset (powerset empty)) (fun x => if bool (x = empty) = T then a else b) ↔ _
  rw [mem_image]
  simp only [bool_eq_T]
  constructor
  · intro ⟨y, _, h⟩
    by_cases hy : y = empty <;> simp [hy] at h <;> simp [h]
  · intro h
    rcases h with rfl | rfl
    · refine ⟨empty, mem_powerset.2 fun y hy => absurd hy (not_mem_empty y), by simp⟩
    · refine ⟨single empty, mem_powerset.2 fun y hy => ?_, ?_⟩
      · rw [mem_single.1 hy]; exact mem_powerset.2 fun w hw => hw
      · have h : single empty ≠ empty := fun h => empty_ne_T h.symm
        simp [h]

theorem mem_union' {z a b : ZFSet} : z ∈ model.union a b ↔ z ∈ a ∨ z ∈ b := by
  show z ∈ sUnion (model.upair a b) ↔ _
  rw [mem_sUnion]
  constructor
  · intro ⟨y, hy, hz⟩
    rcases mem_upair.1 hy with rfl | rfl
    · exact .inl hz
    · exact .inr hz
  · intro h; rcases h with h | h
    · exact ⟨a, mem_upair.2 (.inl rfl), h⟩
    · exact ⟨b, mem_upair.2 (.inr rfl), h⟩

theorem succ_eq (x : ZFSet) : model.union (model.addElt x model.emptyset) x = succ x := by
  apply ext; intro z
  unfold succ Model.addElt
  rw [mem_union', mem_union', ZFSet.mem_union, mem_upair, mem_single]
  simp [not_mem_empty z, show model.emptyset = empty from rfl]

/-! ## The axioms -/

set_option maxRecDepth 100000 in
theorem axioms : model.Axioms := by
  have hb : ∀ {A : ZFSet}, model.holds A ↔ A = T := Iff.rfl
  constructor
  case eqTrueI => exact fun _ h => Model.holds_eq.2 h
  case choose_det =>
    intro P Q h
    show epsilon _ = epsilon _
    congr; funext x; exact propext (Model.holds_iff.1 (h x))
  case inIsBool =>
    intro x A
    apply Model.holds_eq.2
    show (if bool (x ∈ A) = T then T else empty) = bool (x ∈ A)
    unfold bool; by_cases h : x ∈ A <;> simp [h, empty_ne_T]
  case extension =>
    intro A B
    simp only [Model.holds_iff, Model.holds_eq, Model.holds_All, holds_mem]
    exact ⟨fun h z => h ▸ Iff.rfl, ext⟩
  case UNION =>
    intro A S
    simp only [Model.holds_iff, Model.holds_bEx, holds_mem]
    exact mem_sUnion
  case SUBSET =>
    intro A S
    simp only [Model.holds_iff, Model.holds_bAll, holds_mem]
    exact mem_powerset
  case setOfAll =>
    intro y S e
    simp only [Model.holds_iff, Model.holds_Ex, Model.holds_conj, Model.holds_eq, holds_mem]
    exact mem_image
  case subsetOf =>
    intro y S P
    simp only [Model.holds_iff, Model.holds_conj, holds_mem]
    exact mem_sep (P := fun y => P y = T)
  case infinity =>
    simp only [Model.holds_conj, Model.holds_bAll, holds_mem, succ_eq]
    refine ⟨mem_omega.2 ⟨0, rfl⟩, fun x hx => ?_⟩
    obtain ⟨n, rfl⟩ := mem_omega.1 hx
    exact mem_omega.2 ⟨n + 1, rfl⟩
  case foundation =>
    intro A
    simp only [Model.holds_disj, Model.holds_eq, Model.holds_bEx, Model.holds_bAll, Model.notin,
      Model.holds_not, holds_mem]
    rcases ZFSet.foundation A with h | h
    · exact .inl (ext fun z => ⟨fun hz => absurd hz (h z), fun hz => absurd hz (not_mem_empty z)⟩)
    · exact .inr h
  case DOMAIN => exact fun S e => Model.holds_eq.2 (DOMAIN_Fcn S e)
  case fapply => exact fun v S e hv => Model.holds_eq.2 (fapply_Fcn (holds_mem.1 hv))
  case fcnIsAFcn =>
    intro S e
    apply Model.holds_eq.2
    show Fcn S e = Fcn (DOMAIN (Fcn S e)) (fapply (Fcn S e))
    rw [DOMAIN_Fcn]; exact Fcn_congr fun x hx => (fapply_Fcn hx).symm
  case fcnEqual =>
    intro f g hf hg hd hv
    replace hf : f = Fcn (DOMAIN f) (fapply f) := Model.holds_eq.1 hf
    replace hg : g = Fcn (DOMAIN g) (fapply g) := Model.holds_eq.1 hg
    replace hd : DOMAIN f = DOMAIN g := Model.holds_eq.1 hd
    simp only [Model.holds_bAll, Model.holds_eq, holds_mem] at hv
    rw [hf, hg, hd]; exact Fcn_congr hv
  case FuncSet =>
    intro f S T'
    simp only [Model.holds_iff, Model.holds_conj, Model.holds_bAll, Model.holds_eq, holds_mem,
      Model.isAFcn]
    exact mem_FuncSet
  case addint_def => exact fun _ _ _ _ => rfl
  case multint_def => exact fun _ _ _ _ => rfl
  case int_leq_def => exact fun _ _ _ _ => rfl
  case int_div_def => exact fun _ _ _ _ => rfl

end ZFModel
end

/-- TLAPS's object logic has a model. -/
theorem consistent : ∃ M : Model ZFSet, M.Axioms := ⟨ZFModel.model, ZFModel.axioms⟩

end Manyanlib.Ref.Spec
