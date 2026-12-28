import Lean
import Manyanlib.Ref.Spec.Arith

/-! # `tla_arith`: `tla`'s goals of integers and logic

Integers of `Int`, `Nat` and `a..b` become Lean's, and `+`, `-`, `*`, `\div`,
`%`, the orders and `IF` theirs, each by a fact of the model's axioms;
`omega` then closes. -/

namespace Manyanlib.Ref.Spec.Model
variable {U : Type _} {M : Model U}

theorem ofInt_eq_iff (h : M.Axioms) {a b : _root_.Int} : M.ofInt a = M.ofInt b ↔ a = b :=
  ⟨ofInt_inj h, congrArg _⟩

theorem mem_Int_iff (h : M.Axioms) {k : U} : M.holds (M.mem k M.Int) ↔ ∃ z, k = M.ofInt z :=
  ⟨Int_ofInt h, fun ⟨z, e⟩ => e ▸ ofInt_mem_Int h z⟩

theorem mem_Nat_iff (h : M.Axioms) {k : U} : M.holds (M.mem k M.Nat) ↔ ∃ z, k = M.ofInt z ∧ 0 ≤ z :=
  ⟨fun hk => let ⟨z, e⟩ := Int_ofInt h (Nat_sub_Int h hk); ⟨z, e, (ofInt_mem_Nat h).1 (e ▸ hk)⟩,
    fun ⟨_, e, hz⟩ => e ▸ (ofInt_mem_Nat h).2 hz⟩

theorem subint_mem_Int (h : M.Axioms) {a b : U} (ha : M.holds (M.mem a M.Int)) (hb : M.holds (M.mem b M.Int)) :
    M.holds (M.mem (M.subint a b) M.Int) := by
  obtain ⟨x, rfl⟩ := Int_ofInt h ha; obtain ⟨y, rfl⟩ := Int_ofInt h hb
  rw [subint_ofInt h]; exact ofInt_mem_Int h _

/-- `a % b`, of `a \in Int`, `b \in Nat` and `b > 0`, is in `0..b-1`: the index of a ring. -/
theorem mod_mem_intvl (h : M.Axioms) {a b : U} (ha : M.holds (M.mem a M.Int)) (hb : M.holds (M.mem b M.Nat))
    (hp : M.holds (M.less (M.ofInt 0) b)) :
    M.holds (M.mem (M.mod a b) (M.intvl (M.ofInt 0) (M.subint b (M.ofInt 1)))) := by
  obtain ⟨x, rfl⟩ := Int_ofInt h ha
  obtain ⟨n, rfl, -⟩ := (mem_Nat_iff h).1 hb
  have hp' := holds_conj.1 hp
  have h1 := (holds_leq_ofInt h).1 hp'.1
  have h2 : (0 : _root_.Int) ≠ n := fun e => holds_not.1 hp'.2 (holds_eq.2 (by rw [e]))
  rw [mod_ofInt h _ _ (by omega), subint_ofInt h, holds_mem_intvl h]
  exact ⟨_, rfl, Int.emod_nonneg _ (by omega), by have := Int.emod_lt_of_pos x (show 0 < n by omega); omega⟩

/-- `∃ k ∈ Int, P k` as a witness `ofInt z`, in the form `mem_Int_iff` leaves. -/
theorem exists_ofInt_and {P : U → Prop} : (∃ k, (∃ z, k = M.ofInt z) ∧ P k) ↔ ∃ z, P (M.ofInt z) :=
  ⟨fun ⟨_, ⟨z, e⟩, p⟩ => ⟨z, e ▸ p⟩, fun ⟨z, p⟩ => ⟨_, ⟨z, rfl⟩, p⟩⟩

open Classical in
theorem cond_ite (A t e : U) : M.cond A t e = if M.holds A then t else e := by
  split
  · exact cond_pos (by assumption) t e
  · exact cond_neg (by assumption) t e

end Manyanlib.Ref.Spec.Model

namespace Manyanlib.Ref.Spec
open Manyanlib.Ref.Spec.Model

/-- A divisor of a positive number is at most it: `i * q = m`, `m > 0`, `0 ≤ i` give `i ≤ i * q`. -/
theorem int_le_mul_of_ne_zero {a c : _root_.Int} (ha : 0 ≤ a) (hne : a * c ≠ 0) (hc : 0 ≤ a * c) :
    a ≤ a * c := by
  by_cases h : 0 < c
  · have := _root_.Int.mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) ha
    omega
  · have : a * c ≤ 0 := _root_.Int.mul_nonpos_of_nonneg_of_nonpos ha (by omega)
    omega

open Lean Elab Tactic Meta in
/-- Takes apart each hypothesis that is an `∧` or an `∃`, and then an `∨`,
of those no more than five in a case: 32 goals at most. -/
elab "tla_cases" : tactic => do
  let rec go (g : MVarId) (fuel ors : Nat) : MetaM (List MVarId) := g.withContext do
    let fuel + 1 := fuel | return [g]
    let mut or? := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← whnfR (← instantiateMVars d.type)
      if t.isAppOf ``And || t.isAppOf ``Exists then
        let gs ← g.cases d.fvarId
        return (← gs.toList.mapM fun s => go s.mvarId fuel ors).flatten
      if t.isAppOf ``Or && or?.isNone then or? := some d.fvarId
    let (some v, n + 1) := (or?, ors) | return [g]
    let gs ← g.cases v
    return (← gs.toList.mapM fun s => go s.mvarId fuel n).flatten
  liftMetaTactic fun g => go g 64 5

open Lean in
/-- A step's wall-clock cap, in seconds; 0, the default, is none. Heartbeats do not count a
loop that allocates little (a `grind` that loops in `Grind.registerParent`), so a step can run
away. A step the cap stops is a failed alternative like any other: it can lose a proof, never
gain one. With the cap on, which steps close depends on the machine's speed. -/
register_option tla.wallSecs : Nat := {
  defValue := 0
  descr := "seconds a `tla_bounded` or `tla_capped` step may run before it fails (0: no cap)" }

open Lean Elab Tactic in
/-- `withWallCap x`: `x` within `tla.wallSecs` seconds; `x` itself if that is 0, or if an
enclosing step has the cap already. A thread sets a token of the step's own, which only `x`
sees, once the time is up or the caller's token is set (an editor's cancel still reaches
`x`). The interrupt the time makes is turned into an ordinary error at the edge of `x`:
Lean's `tryCatchRuntimeEx` does not catch an interrupt, so left alone it goes past `first`
and drops the theorem. -/
def withWallCap {α : Type} (x : TacticM α) : TacticM α := do
  let ctx ← readThe Core.Context
  let wall := tla.wallSecs.get ctx.options
  if wall == 0 || ctx.options.getBool `tla.walled false then x else do
    let tk ← IO.CancelToken.new
    let done ← IO.mkRef false
    let fired ← IO.mkRef false
    let outerSet : BaseIO Bool := match ctx.cancelTk? with | some o => o.isSet | none => pure false
    let _ ← IO.asTask (prio := .dedicated) do
      let mut ms := 0
      while ms < wall * 1000 && !(← done.get) && !(← outerSet) do
        IO.sleep 200; ms := ms + 200
      unless (← done.get) do
        if ms ≥ wall * 1000 && !(← outerSet) then fired.set true
        tk.set
    try
      withTheReader Core.Context
        (fun c => { c with cancelTk? := some tk, options := c.options.setBool `tla.walled true }) <|
        mapCoreM (fun {β} (y : CoreM β) c st => EIO.tryCatch (y c st) fun ex => do
          throw (if ex.isInterrupt && (← fired.get) then .error c.ref "out of time" else ex)) x
    finally done.set true

open Lean Elab Tactic in
/-- `tla_bounded n t`: `t` within `n` thousand heartbeats, and within `tla.wallSecs` seconds
if that is set. Running out, of those or of depth, is a failure `first` goes on from, not an
error of the file: `withoutRecover`, or `all_goals` would log it and admit the goal.

A bound of a million or more is a step's, and the step's alternatives share it: the heartbeats
the theorem has used so far, which are those of the alternatives that failed before this one
(a generated theorem is one step), are taken off it, so a step none of its alternatives
closes costs `n` in all, not `n` for each. A smaller bound (a `grind`'s, inside a step) is of
its own call, and so is a `tla_bounded` inside another: it keeps its own `n`, not what is left
of the outer's. -/
elab "tla_bounded " n:num t:tacticSeq : tactic => do
  let s ← saveState
  let ctx ← readThe Core.Context
  let total := n.getNat * 1000
  let budget ←
    if n.getNat < 1000000 || ctx.options.getBool `tla.bounded false then pure total
    else
      let used := (← IO.getNumHeartbeats) - ctx.initHeartbeats
      if used ≥ total then throwError "tla_bounded: the step's heartbeats are spent"
      pure (total - used)
  tryCatchRuntimeEx
    (withoutRecover <| withCurrHeartbeats <|
      withTheReader Core.Context
        (fun c => { c with maxHeartbeats := budget, options := c.options.setBool `tla.bounded true }) <|
        withWallCap (evalTactic t))
    fun _ => do s.restore; throwError "tla_bounded: out of heartbeats, depth or time"

open Lean Meta Elab Tactic in
/-- `tla_wit`: of a goal `∃ z : Int, P z`, a witness found among `1`, `0`, the integers
of the context, and their differences and sums, whichever `grind` closes the rest with. -/
elab "tla_wit" : tactic => withMainContext do
  let t ← whnfR (← (← getMainGoal).getType)
  let int := mkConst ``_root_.Int
  unless (← if t.isAppOfArity ``Exists 2 then isDefEq (t.getArg! 0) int else pure false) do
    throwError "tla_wit: not an integer ∃"
  let mut vs : Array Lean.Expr := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isDefEq d.type int) then vs := vs.push d.toExpr
  let mut cs : Array Lean.Expr := #[mkIntLit 1, mkIntLit 0] ++ vs
  for a in vs do
    for b in vs do
      unless a == b do cs := cs.push (← mkAppM ``HSub.hSub #[a, b])
  for a in vs do
    for b in vs do
      if a.fvarId!.name.hash < b.fvarId!.name.hash then cs := cs.push (← mkAppM ``HAdd.hAdd #[a, b])
  let s ← saveState
  for c in cs do
    try
      evalTactic (← `(tactic| (refine ⟨$(← Term.exprToSyntax c), ?_⟩; tla_bounded 500 grind)))
      return
    catch _ => s.restore
  throwError "tla_wit: no witness among the integers"

/-- `tla_ints h`: hypotheses and goals rewritten with each other, integer
terms as Lean's. `decide` settles the `0 < b` of `\div` and `%` for a
literal `b`; another divisor stays. -/
syntax "tla_ints " term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tla_ints $h) => `(tactic|
    simp_all (config := { decide := true }) only [cond_ite, holds_not, holds_conj, holds_disj, holds_eq,
      addint_ofInt $h, subint_ofInt $h, multint_ofInt $h, div_ofInt $h, mod_ofInt $h, ofInt_eq_iff $h,
      holds_leq_ofInt $h, exists_eq_left', exists_and_left, exists_ofInt_and])

/-- `tla_arith h`: integers of `Int`, `Nat` and `a..b` as Lean's, and `omega`. -/
syntax "tla_arith " term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tla_arith $h) => `(tactic| tla_bounded 200000 (
    simp (config := { failIfUnchanged := false }) only [holds_mem_intvl $h, mem_Int_iff $h, mem_Nat_iff $h,
      Model.less, holds_imp, holds_conj, holds_disj, holds_iff, holds_eq, holds_not, holds_bAll, holds_bEx,
      holds_All, holds_Ex] at *
    all_goals intros
    all_goals try and_intros
    all_goals tla_cases
    all_goals try tla_ints $h
    all_goals repeat' split
    all_goals try tla_ints $h
    all_goals try and_intros
    all_goals (first
      | trivial | omega | exact ⟨_, rfl, by omega⟩ | exact ⟨_, rfl⟩
      | exact int_le_mul_of_ne_zero (by assumption) (by assumption) (by assumption)
      | tla_wit
      -- `(∃ ..) ∧ (∃ ..) ↔ (∃ ..) ∧ (∃ ..)`: each way, witnesses made of the hypotheses'
      | (refine Iff.intro ?_ ?_ <;> intro <;> tla_cases <;> and_intros <;> first | omega | tla_wit)
      | grind)))

end Manyanlib.Ref.Spec
