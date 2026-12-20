import Manyanlib.Ref.Spec.Models
import Manyanlib.Ref.Spec.Tuples
import Manyanlib.Ref.Spec.Rep

/-!
# Model values can be fresh

The theorems about ref's verdicts hold in every model of TLAPS's axioms
whose model values are `Fresh`: each is itself only, as TLC has them. This
file shows such model values exist, in the model of sets
(`Manyanlib/Ref/Spec/Models.lean`), so the premise is not empty (`fresh_exists`).

`K` is the set of what every value of ref's stands for with model values
all `{}`, and the model value `m` is `{K, "m"}`. A value with no model value
in it stands for a member of `K`; one with a model value in it has `K` in
a member of a member, at least. Neither is `{K, "m"}`, whose members are
`K` and a member of `K`, without a cycle of `∈`.
-/
namespace Manyanlib.Ref.Spec
open ZFSet ZFModel Relation

noncomputable section

namespace FreshModel

/-- No set is a member of a member of ... itself. -/
theorem transGen_irrefl (x : ZFSet) : ¬ TransGen Mem x x := fun h =>
  have hacc : Acc (TransGen Mem) x := (mem_wf.apply x).transGen
  let rec go : ∀ y, Acc (TransGen Mem) y → TransGen Mem y y → False
    | y, ⟨_, ih⟩, hy => go y (ih y hy) hy
  go x hacc h

def ι0 : _root_.String → ZFSet := fun _ => empty
def K : ZFSet := range fun v : Val => model.ofVal ι0 v
def ι (m : _root_.String) : ZFSet := pair K (model.str m)

theorem ofVal_mem_K (v : Val) : model.ofVal ι0 v ∈ K := mem_range.2 ⟨v, rfl⟩

theorem str_mem_K (s : _root_.String) : model.str s ∈ K := by
  have := ofVal_mem_K (.str s); rwa [Model.ofVal] at this

theorem mem_enum {x : ZFSet} {l : List ZFSet} : x ∈ model.enum l ↔ x ∈ l := by
  rw [← holds_mem]; exact Model.holds_mem_enum axioms

/-- A value of ref's stands for what it does with model values `{}`, or
has `K` in what it stands for, a member of a member at least where it is
not a model value. -/
theorem reach : ∀ v : Val, model.Wf ι v →
    model.ofVal ι v = model.ofVal ι0 v ∨ ((∀ m, v ≠ .model m) → ∃ e, e ∈ model.ofVal ι v ∧ TransGen Mem K e) ∧
      TransGen Mem K (model.ofVal ι v)
  | .bool _, _ | .int _, _ | .str _, _ | .lazy _, _ => .inl (by simp only [Model.ofVal])
  | .model m, _ => .inr ⟨fun h => absurd rfl (h m), by rw [Model.ofVal]; exact .single (mem_pair.2 (.inl rfl))⟩
  | .set l, w => by
    rw [Model.wf_set] at w
    by_cases hall : ∀ u ∈ l, model.ofVal ι u = model.ofVal ι0 u
    · exact .inl (by rw [Model.ofVal_set, Model.ofVal_set, List.map_congr_left hall])
    · obtain ⟨u, hu, hne⟩ : ∃ u ∈ l, model.ofVal ι u ≠ model.ofVal ι0 u :=
        Classical.byContradiction fun hn => hall fun u hu => Classical.byContradiction fun hne => hn ⟨u, hu, hne⟩
      have hk : TransGen Mem K (model.ofVal ι u) := ((reach u (w u hu)).resolve_left hne).2
      have hm : model.ofVal ι u ∈ model.ofVal ι (.set l) := by
        rw [Model.ofVal_set, mem_enum]; exact List.mem_map_of_mem hu
      exact .inr ⟨fun _ => ⟨_, hm, hk⟩, .tail hk hm⟩
  | .fcn g, w => by
    have w' := Model.wf_fcn.1 w
    by_cases hall : ∀ p ∈ g, model.ofVal ι p.1 = model.ofVal ι0 p.1 ∧ model.ofVal ι p.2 = model.ofVal ι0 p.2
    · refine .inl ?_
      rw [Model.ofVal_fcn, Model.ofVal_fcn,
        List.map_congr_left (f := fun p : Val × Val => model.ofVal ι p.1) (g := fun p : Val × Val => model.ofVal ι0 p.1) fun p hp => (hall p hp).1,
        List.map_congr_left (f := fun p : Val × Val => (model.ofVal ι p.1, model.ofVal ι p.2))
          (g := fun p : Val × Val => (model.ofVal ι0 p.1, model.ofVal ι0 p.2)) fun p hp => by
          simp only [(hall p hp).1, (hall p hp).2]]
    · obtain ⟨p, hp, hne⟩ : ∃ p ∈ g, model.ofVal ι p.1 ≠ model.ofVal ι0 p.1 ∨ model.ofVal ι p.2 ≠ model.ofVal ι0 p.2 :=
        Classical.byContradiction fun hn => hall fun p hp =>
          ⟨Classical.byContradiction fun h1 => hn ⟨p, hp, .inl h1⟩, Classical.byContradiction fun h2 => hn ⟨p, hp, .inr h2⟩⟩
      -- the pair of `p` is a member, and has `K` in it
      have hpair : kpair (model.ofVal ι p.1) (model.ofVal ι p.2) ∈ model.ofVal ι (.fcn g) := by
        rw [← Model.lookup_ofVal w'.2 hp, Model.ofVal_fcn]
        exact kpair_mem_Fcn.2 ⟨mem_enum.2 (List.mem_map_of_mem (f := fun p => model.ofVal ι p.1) hp), rfl⟩
      have hk : TransGen Mem K (kpair (model.ofVal ι p.1) (model.ofVal ι p.2)) := by
        rcases hne with hne | hne
        · have := ((reach p.1 (w'.1 p hp).1).resolve_left hne).2
          exact .tail (.tail this (mem_single.2 rfl)) (mem_pair.2 (.inl rfl))
        · have := ((reach p.2 (w'.1 p hp).2).resolve_left hne).2
          exact .tail (.tail this (mem_pair.2 (.inr rfl))) (mem_pair.2 (.inr rfl))
      exact .inr ⟨fun _ => ⟨_, hpair, hk⟩, .tail hk hpair⟩
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ l›; omega)
    | (have := List.sizeOf_lt_of_mem hp; rcases p with ⟨_, _⟩; simp at *; omega)

theorem fresh : model.Fresh ι := by
  intro m v w e
  by_cases hv : ∃ m', v = .model m'
  · obtain ⟨m', rfl⟩ := hv
    rw [Model.ofVal] at e
    rcases pair_eq e with ⟨_, h⟩ | ⟨h, _⟩
    · rw [Model.str_inj axioms h]
    · exact absurd (.single (h ▸ str_mem_K m')) (transGen_irrefl K)
  · have hv : ∀ m', v ≠ .model m' := fun m' h => hv ⟨m', h⟩
    rcases reach v w with h | ⟨h, -⟩
    · -- `{K, "m"}` a member of `K`
      have : ι m ∈ K := e ▸ h ▸ ofVal_mem_K v
      exact absurd (.tail (.single (mem_pair.2 (.inl rfl))) this) (transGen_irrefl K)
    · obtain ⟨x, hx, hk⟩ := h hv
      rw [← e] at hx
      rcases mem_pair.1 hx with rfl | rfl
      · exact absurd hk (transGen_irrefl _)
      · exact absurd (.tail hk (str_mem_K m)) (transGen_irrefl K)

end FreshModel

end

/-- Some model of TLAPS's axioms has model values `Fresh`. -/
theorem fresh_exists : ∃ (V : Type 1) (M : Model V) (ι : _root_.String → V), M.Axioms ∧ M.Fresh ι :=
  ⟨ZFSet, ZFModel.model, FreshModel.ι, ZFModel.axioms, FreshModel.fresh⟩

end Manyanlib.Ref.Spec
