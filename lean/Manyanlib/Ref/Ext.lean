import Manyanlib.Ref.Mono

/-!
# An answer at an unfinished state is the answer once it is whole

Enumeration (`Manyanlib/Ref/Gen.lean`) evaluates an action at a next state it is
still giving values: some variables are given, the others not yet.
Where that evaluation answers, it answers as at every state completing
it (`sem_ext`): the same value, or `undef` again. A variable not given is
`unknown` (`Ctx.var`), and so is anything that needs the state whole
(`Ctx.whole`): a set or function kept unevaluated, which keeps the
state it is made at, and `(ENABLED A)'`. The proof is the walk
(`Manyanlib/Ref/Walk.lean`) with `Refines` for the answers, as in
`Manyanlib/Ref/Mono.lean`, and `Ext` for the states.
-/
namespace Manyanlib.Ref

/-- `t2` gives each variable `t1` gives, the same value. -/
def State.Sub (t1 t2 : State) : Prop := ∀ x v, t1.lookup x = some v → t2.lookup x = some v

/-- `σ2` completes `σ1`: the same, or the same but for a next state
`σ1` has unfinished and `σ2` gives at least as much of. -/
def St.Ext (vars : List String) (σ1 σ2 : St) : Prop :=
  σ1 = σ2 ∨ σ1.cur = σ2.cur ∧ σ1.primed = σ2.primed ∧
    ∃ t1 t2, σ1.nxt = some t1 ∧ σ2.nxt = some t2 ∧ t1.Sub t2 ∧ vars.any (fun y => (t1.lookup y).isNone)

theorem ext_srel (vars) : SRel Refines.rel vars (St.Ext vars) where
  refl _ := .inl rfl
  cur | .inl e => e ▸ rfl | .inr ⟨h, _⟩ => h
  primed | .inl e => e ▸ rfl | .inr ⟨_, h, _⟩ => h
  prime
    | .inl e => .inl (e ▸ rfl)
    | .inr ⟨hc, _, t1, t2, h1, h2, hs, hu⟩ => .inr ⟨hc, rfl, t1, t2, h1, h2, hs, hu⟩
  var
    | .inl e, _ => e ▸ Refines.refl
    | .inr ⟨hc, hp, t1, t2, h1, h2, hs, _⟩, x => by
      unfold Ctx.var
      rw [hp, hc]
      split
      · rw [h1, h2]
        simp only
        cases e : t1.lookup x with
        | none => exact Refines.unknown
        | some v => rw [hs x v e]; exact Refines.refl
      · exact Refines.refl
  whole
    | .inl e => .inl e
    | .inr ⟨_, _, t1, _, h1, _, _, hu⟩ => .inr ⟨by rw [h1]; simpa using hu, fun why b => show Refines (.error (.unknown why)) b from Refines.unknown⟩

/-- At every depth, an evaluation at an unfinished state and one at a
state completing it answer alike where the first answers. -/
theorem tie_ext (O w) (hO : ORel Refines.rel O O) : ∀ n, CRel Refines.rel (St.Ext w.vars) (tie O w n) (tie O w n)
  | 0 => ⟨WRel.refl _ _, ext_srel _, hO, fun _ _ _ _ _ => trivial, fun _ _ => trivial,
          fun _ _ => trivial, fun _ _ => trivial⟩
  | n + 1 => (tie_ext O w hO n).succ hO

theorem sem_ext (O w) (hO : ORel Refines.rel O O) (n) {σ1 σ2} (h : St.Ext w.vars σ1 σ2) (ρ e) :
    Refines (sem O w n σ1 ρ e) (sem O w n σ2 ρ e) :=
  (tie_ext O w hO n).ev σ1 σ2 h ρ e

end Manyanlib.Ref
