import Manyanlib.Ref.Spec.Complete
import Manyanlib.Ref.Graph

/-!
# The states `ref model` counts are distinct states in every model

`Model.states_exact` counts states as ref's values. Two states ref tells apart can be one in
every model (`x = ""` and `x = <<>>`, `Manyanlib/Ref/Spec/Apart.lean`), so that count is not
the number of states of a model. Where `=` finds, for each two states, a variable
they differ at (`statesApart`), each model has them apart too: the count is the number
of distinct states in every model (`states_distinct`).
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

/-- `=` finds a variable of `vars` at which `s` and `t` differ. -/
def told (c : Ctx) (vars : List _root_.String) (s t : State) : Bool :=
  vars.any fun x => match s.lookup x, t.lookup x with
    | some a, some b => match c.eq a b with | .ok false => true | _ => false
    | _, _ => false

/-- The pairs of `l` that `told` does not find apart: where the count may be more than the model's. -/
def untold (c : Ctx) (vars : List _root_.String) : List State → List (State × State)
  | [] => []
  | s :: l => (l.filter fun t => !told c vars s t).map (s, ·) ++ untold c vars l

/-- Each two of `l` are `told` apart. -/
def statesApart (c : Ctx) (vars : List _root_.String) (l : List State) : Bool := (untold c vars l).isEmpty

section
variable {U : Type _} {M : Model U} (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
include h hι

theorem stateOf_ne {w : World} {n : _root_.Nat} {vars : List _root_.String} {s t : State}
    (hs : StateOk M ι vars s) (ht : StateOk M ι vars t) (ht' : told (tie Oracle.exec w n) vars s t = true) :
    stateOf M ι s ≠ stateOf M ι t := by
  obtain ⟨x, -, hx⟩ := List.any_eq_true.1 ht'
  intro e
  cases hsx : s.lookup x with
  | none => simp [hsx] at hx
  | some a =>
    cases htx : t.lookup x with
    | none => simp [hsx, htx] at hx
    | some b =>
      simp only [hsx, htx] at hx
      cases hq : (tie Oracle.exec w n).eq a b with
      | error => simp [hq] at hx
      | ok r =>
        cases r with
        | true => simp [hq] at hx
        | false =>
          have pa := hs _ (mem_of_lookup hsx)
          have pb := ht _ (mem_of_lookup htx)
          have := (eq_sound h hι w n pa.2.1 pb.2.1 pa.2.2 pb.2.2 hq).2
          have e' := congrFun e x
          simp only [stateOf, hsx, htx, Option.map_some, Option.getD_some] at e'
          exact absurd (this e') (by simp)

omit h hι in
theorem untold_pairwise {c : Ctx} {vars : List _root_.String} :
    ∀ {l : List State}, untold c vars l = [] → l.Pairwise fun s t => told c vars s t = true
  | [], _ => .nil
  | a :: l, hu => by
    simp only [untold, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hu
    exact .cons (fun t ht => by simpa using hu.1 t ht) (untold_pairwise hu.2)

theorem nodup_stateOf {w : World} {n : _root_.Nat} {vars : List _root_.String} {l : List State}
    (hl : ∀ s ∈ l, StateOk M ι vars s) (hu : statesApart (tie Oracle.exec w n) vars l = true) :
    (l.map (stateOf M ι)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact (untold_pairwise (List.isEmpty_iff.1 hu)).imp_of_mem fun {a b} ha hb ht => stateOf_ne h hι (hl a ha) (hl b hb) ht

end

universe u in
/-- Where `ref model` searches a module and specification of the fragment, and `=` finds each two of the
states it counts apart (`statesApart`), its count is the number of distinct states in every model: the
states, as a model has them, are each once. -/
theorem states_distinct {θ : Kinds} {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {levels outside} (hx : md.explore = .ok (levels, outside))
    (hA : statesApart md.c vars (graph levels).states.toList = true)
    {V : Type u} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2) :
    ((graph levels).states.toList.map (stateOf M ι)).Nodup := by
  obtain ⟨init, hin, -, hmem⟩ := Model.states_exact hx
  refine nodup_stateOf hM hι (w := w) (n := n) (fun s hs => ?_) (hc ▸ hA)
  obtain ⟨k, r⟩ := (hmem s).1 hs
  obtain ⟨is, his, p, h0, hst, rfl⟩ := reach_run hin r
  exact run_ok mo hc hwd hwv hu hi hb his h0 hst hM hι (hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)) hΓw k (Nat.le_refl k)
end Manyanlib.Ref.Spec.Model
