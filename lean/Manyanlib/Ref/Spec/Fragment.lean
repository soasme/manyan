import Manyanlib.Ref.Spec.Binders
import Manyanlib.Ref.Spec.Lazy
import Manyanlib.Ref.Mono
import Manyanlib.Ref.Spec.Local
import Manyanlib.Ref.Spec.Recursive

/-!
# The fragment ref's evaluator is proved of

The fragment `Core` and its set expressions `SetE`, the module's definitions `DefsRep`, the names
`EnvRep` binds, and what ref's values stand for in every model: the lemmas `Correct.lean`'s induction
on ref's depth uses, and those it needs of a function ref keeps unevaluated (`FcnLazy.lean`).
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

/-- What the fragment reads of each operator's name: which of its
parameters are operators (`params`), and whether it is a set it may keep
unevaluated (`sets`), applied only where a set may be. -/
structure Kinds where
  params : _root_.String → List Bool
  sets : _root_.String → Bool := fun _ => false
  /-- The recursive operators (`Kinds.recs`). -/
  recursive : _root_.String → Bool := fun _ => false
  /-- The definitions `f == [x \in S |-> e]`: functions ref keeps unevaluated, named only where
  they are applied, under `DOMAIN`, `EXCEPT`ed and compared (`FcnE`). -/
  fcns : _root_.String → Bool := fun _ => false
  /-- The module has an `ENABLED` (or an `A \cdot B`) and no recursive function: no recursive function's depth of
  evaluation matters to what a name stands for. `ENABLED` is then of the fragment (`Core.enabled`), as ref answers it
  from a search at a depth of its own; so is `A \cdot B` (`Core.cdot`) where no operator is recursive either (`enab`). -/
  flat : Bool := false
  /-- The depth of that search (`enabledOk_oracle`), at least: where the module is `flat` with a recursive operator, and a
  world answers `ENABLED`, names stand for what an environment of that depth beneath the evaluation's gives them
  (`Kinds.shift`). -/
  depth : _root_.Nat := 11000
  /-- The module has an `ENABLED` (or an `A \cdot B`) and a recursive operator, a recursive function or not: a world that
  answers `ENABLED` searches at `depth`, and names stand for what an environment of that depth beneath the evaluation's
  gives them (`Kinds.shift`); the search's own world, with no answer, raises the recursive functions of that environment to
  its depth (`EnvRep.blind`). `ENABLED` and `\cdot` are then of the fragment (`Core.enabled`, `Core.cdot`). -/
  deep : Bool := false
  /-- The module has no recursive operator, and an `ENABLED` (or `\cdot`) is read: `ENABLED` is then of the fragment
  (`Core.enabled`) beside recursive functions too, which `EnvRep.raiseFcn` carries to the search's depth. -/
  enab : Bool := false
  /-- The module has a recursive operator and an `A \cdot B` is read (so `enab` is not): `\cdot` is then of the fragment
  (`Core.cdotU`) where its operands mention only `ag` names and no `LET`, operator argument or recursive function is
  read (`EnvRep` says so of each of those), so that `EnvRep.raise_unread` moves the environment to the search's depth. -/
  cdotU : Bool := false
  /-- The definitions `\cdot`'s operands may read: neither recursive, hidden, nor reading a definition (`ModClean`). -/
  clean : List _root_.String := []
  /-- The names the module defines or binds as parameters, of which `\cdot`'s operands may mention only those of `clean`
  (`Kinds.ag`). -/
  bound : List _root_.String := []
  /-- The operator parameters (`kindAt`) a set-valued operator may be passed for (`LAMBDA a : SUBSET a`, `F(SUBSET)`):
  the parameter's own name is then a set (`sets`), and its calls are set expressions. -/
  setPar : _root_.String → List Bool := fun _ => []

instance : CoeFun Kinds (fun _ => _root_.String → List Bool) := ⟨Kinds.params⟩

/-- The recursive operators: none where the module has none (`enab`). -/
def Kinds.recs (θ : Kinds) (x : _root_.String) : Bool := !θ.enab && θ.recursive x

theorem Kinds.recs_enab {θ : Kinds} (h : θ.enab = true) (x : _root_.String) : θ.recs x = false := by
  simp [Kinds.recs, h]

/-- How much deeper than the evaluation's an environment's names stand for: where the module is `deep` (an `ENABLED` or `\cdot`
beside a recursive operator, with or without a recursive function) and a world answers `ENABLED`, the search's depth
(`Kinds.depth`), so that no environment of the evaluation is shallower than the search (`enabledOk_oracle`); else none. Where no
operator is recursive, `EnvRep.raise` and `EnvRep.raiseFcn` carry an environment to the search's depth instead. -/
def Kinds.shift (θ : Kinds) (w : World) : _root_.Nat :=
  if θ.deep && !θ.enab && w.enabled.isSome then θ.depth else 0

theorem Kinds.shift_enab {θ : Kinds} (h : θ.enab = true) (w : World) : θ.shift w = 0 := by simp [Kinds.shift, h]

theorem Kinds.shift_blind {θ : Kinds} {w : World} (h : w.enabled = none) : θ.shift w = 0 := by simp [Kinds.shift, h]

variable {U : Type _} {M : Model U} {ι : _root_.String → U} {θ : Kinds} {Δ : Env} {Δ' : Scope U} (h : M.Axioms)
include h

/-! ## Expressions -/

omit h in
/-- How `op` takes an operator of the fragment apart. -/
theorem op_shape (c : Ctx) {σ ρ o args} (hl : c.lookup ρ o = none) (ho : o ∈ coreOps) :
    c.op σ ρ o args = Ctx.op.strictOp c σ ρ o args ∨
    (∃ p a b, o = "IF" ∧ args = [p, a, b] ∧
      c.op σ ρ o args = (do c.ev σ ρ (if ← guard (c.ev σ ρ p) then a else b))) ∨
    (∃ a v, (o = "=" ∨ o = "#") ∧ args = [a, v] ∧
      c.op σ ρ o args = if a.same v then pure (.bool (o == "=")) else predicate o <|
        bothOpen (operand o (c.ev σ ρ a)) (operand o (c.ev σ ρ v)) fun x y => do c.strict o (← [x, y].mapM c.force)) ∨
    (∃ a v, (o = "/\\" ∨ o = "\\/" ∨ o = "=>") ∧ args = [a, v] ∧
      c.op σ ρ o args = .bool <$> connective o (c.ev σ ρ a >>= asBool) (c.ev σ ρ v >>= asBool)) := by
  simp only [coreOps, List.mem_cons, List.not_mem_nil, or_false] at ho
  unfold Ctx.op; rw [hl]
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨f, rest⟩⟩⟩⟩
  all_goals first
    | (left; rfl)
    | (right; left; exact ⟨_, _, _, rfl, rfl, rfl⟩)
    | (right; right; left; exact ⟨_, _, by decide, rfl, rfl⟩)
    | (right; right; right; exact ⟨_, _, by decide, rfl, rfl⟩)

omit h in
theorem op_if (c : Ctx) {σ ρ p a b} (hl : c.lookup ρ "IF" = none) :
    c.op σ ρ "IF" [p, a, b] = (do c.ev σ ρ (if ← guard (c.ev σ ρ p) then a else b)) := by
  unfold Ctx.op; rw [hl]; rfl

omit h in
theorem op_prime (c : Ctx) {σ ρ e} (hl : c.lookup ρ "'" = none) :
    c.op σ ρ "'" [e] = if σ.primed then undef "a primed expression primed again"
      else c.ev (.mk σ.cur σ.nxt true) ρ e := by
  unfold Ctx.op; rw [hl]; rfl

omit h in
/-- `ENABLED A` where the next state is not yet the current one: it is of the next state, once whole. -/
theorem op_enabled_primed (c : Ctx) {σ ρ e} (hl : c.lookup ρ "ENABLED" = none) (hp : σ.primed = true) :
    c.op σ ρ "ENABLED" [e] = c.whole σ "ENABLED primed where the next state is not complete yet" fun σ =>
      match σ.nxt with
      | some t => c.ev (.mk t none false) ρ (.op "ENABLED" [e])
      | none => undef "ENABLED primed where there is no next state" := by
  unfold Ctx.op; rw [hl]; simp only [hp, ↓reduceIte]; rfl

omit h in
/-- `ENABLED A` of the current state, of a world with no universe of states: the world's answer. -/
theorem op_enabled_cur (c : Ctx) {σ ρ e} (hl : c.lookup ρ "ENABLED" = none) (hp : σ.primed = false)
    (hs : c.w.states = none) :
    c.op σ ρ "ENABLED" [e] = match c.w.enabled with
      | some f => .bool <$> f σ.cur ρ e
      | none => unknown "ENABLED without a universe of states" := by
  unfold Ctx.op; rw [hl]; simp only [hp, hs, Bool.false_eq_true, ↓reduceIte]; rfl

omit h in
theorem op_eq (c : Ctx) {σ ρ o a v} (hl : c.lookup ρ o = none) (ho : o = "=" ∨ o = "#") :
    c.op σ ρ o [a, v] = if a.same v then pure (.bool (o == "=")) else predicate o <|
      bothOpen (operand o (c.ev σ ρ a)) (operand o (c.ev σ ρ v)) (fun x y => do c.strict o (← [x, y].mapM c.force)) := by
  unfold Ctx.op; rw [hl]; rcases ho with rfl | rfl <;> rfl

omit h in
theorem op_unchanged (c : Ctx) {σ ρ e} (hl : c.lookup ρ "UNCHANGED" = none) :
    c.op σ ρ "UNCHANGED" [e] = (do .bool <$> c.unchanged σ ρ e) := by
  unfold Ctx.op; rw [hl]; rfl

omit h in
theorem op_boxAct (c : Ctx) {σ ρ a v} (hl : c.lookup ρ "[A]_" = none) :
    c.op σ ρ "[A]_" [a, v] = .bool <$> connective "\\/" (c.ev σ ρ a >>= asBool) (c.unchanged σ ρ v) := by
  unfold Ctx.op; rw [hl]; rfl

omit h in
theorem op_angleAct (c : Ctx) {σ ρ a v} (hl : c.lookup ρ "<<A>>_" = none) :
    c.op σ ρ "<<A>>_" [a, v] =
      .bool <$> connective "/\\" (c.ev σ ρ a >>= asBool) ((! ·) <$> c.unchanged σ ρ v) := by
  unfold Ctx.op; rw [hl]; rfl

omit h in
theorem strictOp_ok {c : Ctx} {σ ρ o args v} (e : Ctx.op.strictOp c σ ρ o args = .ok v) :
    ∃ vs, args.mapM (fun a => operand o (c.ev σ ρ a)) = .ok vs ∧
      ((o = "app" ∧ c.strict o vs = .ok v) ∨ ∃ vs', vs.mapM c.force = .ok vs' ∧ c.strict o vs' = .ok v) := by
  unfold Ctx.op.strictOp at e
  split at e
  · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e
  replace e := predicate_ok e
  rcases e1 : args.mapM (fun a => operand o (c.ev σ ρ a)) with _ | vs
  · rw [e1] at e; cases e
  rw [e1] at e
  simp only [bind, Except.bind] at e
  refine ⟨vs, rfl, ?_⟩
  split at e
  · rename_i ha; exact .inl ⟨by simpa using ha, e⟩
  · rcases e2 : vs.mapM c.force with _ | vs'
    · rw [e2] at e; cases e
    rw [e2] at e
    exact .inr ⟨vs', rfl, e⟩

omit h in
theorem mapM_force (c : Ctx) : ∀ {vs : List Val}, (∀ v ∈ vs, Ground v) → vs.mapM c.force = .ok vs
  | [], _ => rfl
  | v :: vs, hg => by
    rw [List.mapM_cons, force_ground c (hg v (.head _)), mapM_force c fun u hu => hg u (.tail _ hu)]; rfl

omit h in
theorem lookup_eq {O w n} (ρ : Env) (x : _root_.String) :
    (tie O w n).lookup ρ x = (ρ.lookup x <|> w.defs.lookup x) := by
  unfold Ctx.lookup; rw [tie_w]

omit h in
theorem constant_ok {x : _root_.String} {v : Val} (hx : x ∉ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"])
    (e : Ctx.constant x = .ok v) : x = "BOOLEAN" ∧ v = .set [.bool false, .bool true] := by
  unfold Ctx.constant at e
  split at e
  all_goals first
    | exact absurd (of_decide_eq_true rfl) hx
    | (cases e; exact ⟨rfl, rfl⟩)
    | (simp [unknown, throw, throwThe, MonadExceptOf.throw] at e)

theorem rep_BOOLEAN : Rep M ι (.set [.bool false, .bool true]) (M.enum [M.TRUE, M.FALSE]) := by
  refine ⟨.set (by simp; exact ⟨.bool _, .bool _⟩), wf_set.2 (by simp; exact ⟨by rw [Wf] <;> simp, by rw [Wf] <;> simp⟩), ?_⟩
  rw [ofVal_set, enum_eq_iff h]
  intro z; simp [or_comm]

/-- The names a binder or definition does not take: the operators
`coreOps` and the prime. -/
def reserved : List _root_.String :=
  "$self" :: "$in" :: "$any" :: "'" :: "UNCHANGED" :: "[A]_" :: "<<A>>_" :: "ENABLED" :: "\\cdot" :: "Nat" :: "Int" :: "STRING" :: "SUBSET" :: "Seq" :: "->" :: "\\X" :: "\\EE" :: "\\AA" :: coreOps ++ prelude.map (·.1)

omit h in
theorem reserved_of_core {o : _root_.String} (ho : o ∈ coreOps) : o ∈ reserved := by simp [reserved, ho]

omit h in
theorem core_not_prelude : ∀ o ∈ coreOps, o ∉ prelude.map (·.1) := by decide

omit h in
theorem preludeScope_none {o : _root_.String} (ho : o ∉ prelude.map (·.1)) : M.preludeScope.lookup o = none := by
  unfold Model.preludeScope
  generalize prelude = l at ho
  suffices ∀ ρ : Scope U, ρ.lookup o = none → (l.foldl (fun ρ (x, ps, d) =>
      (x, if ps.isEmpty then .exp (M.den ρ d) else .op fun as => M.den (M.bindParams ps as ++ ρ) d) :: ρ) ρ).lookup o = none
    from this [] rfl
  induction l with
  | nil => exact fun _ h => h
  | cons b l ih =>
    intro ρ h
    obtain ⟨x, ps, d⟩ := b
    have hx : (o == x) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact ho (.head _)
    exact ih (fun h' => ho (.tail _ h')) _ (by simp only [List.lookup, hx]; exact h)

/-- The prelude's operators the theorem covers, of their arities. -/
def preOps : List (_root_.String × _root_.Nat) :=
  [("Head", 1), ("Tail", 1), ("\\o", 2), ("Append", 2), ("SubSeq", 3), ("Cardinality", 1), ("^", 2), ("IsFiniteSet", 1),
   ("PrintT", 1), ("TLCEval", 1), ("Print", 2), ("Assert", 2)]

omit h in
theorem pre_reserved : ∀ p ∈ preOps, p.1 ∈ reserved := by decide

/-- What they mean, as Sequences defines them. -/
noncomputable def preludeOp (M : Model U) : _root_.String → List U → U
  | "Head", [s] => M.fapply s (M.ofInt 1)
  | "Tail", [s] => M.tail s
  | "\\o", [s, t] => M.concat s t
  | "Append", [s, e] => M.concat s (M.tuple [e])
  | "SubSeq", [s, m, n] => M.subseq s m n
  | "Cardinality", [s] => M.cardOf s
  | "^", [a, b] => M.powOf a b
  | "IsFiniteSet", [s] => M.isFiniteOf s
  | "PrintT", [_] => M.TRUE
  | "TLCEval", [v] => v
  | "Print", [_, v] => v
  | "Assert", [v, _] => M.cond (M.eq v M.TRUE) M.TRUE (M.Choice fun _ => M.TRUE)
  | _, _ => M.default

omit h in
theorem preludeScope_pre {o : _root_.String} {k : _root_.Nat} (ho : (o, k) ∈ preOps) :
    ∃ ps ρ₀ d, M.preludeScope.lookup o = some (.op fun as => M.den (M.bindParams ps as ++ ρ₀) d) ∧
      ∀ (As : List (Exp U)) m, As.length = k → M.den (M.bindParams ps (As.map .exp) ++ ρ₀) d m =
        M.preludeOp o (As.map (· m)) := by
  simp only [preOps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ho
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals refine ⟨_, _, _, by simp only [Model.preludeScope, Model.scopeOf, prelude, List.foldl, List.lookup]; rfl, ?_⟩
  · intro As m hl; match As, hl with | [_], _ => rfl
  · intro As m hl; match As, hl with | [_], _ => rfl
  · intro As m hl; match As, hl with | [_, _], _ => rfl
  · intro As m hl; match As, hl with | [_, _], _ => rfl
  · intro As m hl; match As, hl with | [_, _, _], _ => rfl
  · intro As m hl; match As, hl with | [_], _ => rfl
  · intro As m hl; match As, hl with | [_, _], _ => rfl
  · intro As m hl; match As, hl with | [_], _ => rfl
  · intro As m hl; match As, hl with | [_], _ => rfl
  · intro As m hl; match As, hl with | [_], _ => rfl
  · intro As m hl; match As, hl with | [_, _], _ => rfl
  · intro As m hl; match As, hl with | [_, _], _ => rfl

omit h in
/-- `SelectSeq`, as Sequences defines it, of a test `LAMBDA x : body`. -/
theorem preludeScope_select : ∃ F, M.preludeScope.lookup "SelectSeq" = some (.op F) ∧
    ∀ (S : Exp U) (B : Moment U → U → U) m,
      F [.exp S, .op fun es m => B m ((es.headD fun _ => M.default) m)] m = M.selectOf (S m) (B m) :=
  ⟨_, by simp only [Model.preludeScope, Model.scopeOf, prelude, List.foldl, List.lookup]; rfl, fun _ _ _ => rfl⟩

omit h in
theorem strict_in (c : Ctx) (a b : Val) : c.strict "\\in" [a, b] = .bool <$> c.mem a b := by
  unfold Ctx.strict; rfl

omit h in
theorem strict_notin (c : Ctx) (a b : Val) : c.strict "\\notin" [a, b] = .bool <$> (! ·) <$> c.mem a b := by
  unfold Ctx.strict; rfl

omit h in
theorem strict_eq (c : Ctx) (a b : Val) : c.strict "=" [a, b] = .bool <$> c.eq a b := by
  unfold Ctx.strict; rfl

omit h in
theorem strict_ne (c : Ctx) (a b : Val) : c.strict "#" [a, b] = .bool <$> (! ·) <$> c.eq a b := by
  unfold Ctx.strict; rfl

/-- The operators of sets ref may keep unevaluated. -/
def setOps : List _root_.String := ["SUBSET", "Seq", "->", "\\X", "\\cup", "\\cap", "\\", "UNION", "{}"]

omit h in
theorem op_set (c : Ctx) {σ ρ o args} (hl : c.lookup ρ o = none) (ho : o ∈ setOps) :
    c.op σ ρ o args = Ctx.op.strictOp c σ ρ o args := by
  simp only [setOps, List.mem_cons, List.not_mem_nil, or_false] at ho
  unfold Ctx.op; rw [hl]
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨f, rest⟩⟩⟩⟩ <;> rfl

omit h in
theorem mapM_operand {o} {f : Expr → Ref.M Val} : ∀ {args : List Expr} {vs : List Val},
    args.mapM (fun a => operand o (f a)) = .ok vs → args.mapM f = .ok vs
  | [], _, e => e
  | a :: args, vs, e => by
    rw [List.mapM_cons] at e ⊢
    obtain ⟨v, ev, e⟩ := bind_ok e
    obtain ⟨vs', evs, e⟩ := bind_ok e
    rw [operand_ok_iff.1 ev]; simp only [bind, Except.bind]; rw [mapM_operand evs]; exact e

omit h in
theorem strictOp_app {c : Ctx} {σ ρ args v} (e : Ctx.op.strictOp c σ ρ "app" args = .ok v) :
    ∃ vs, args.mapM (c.ev σ ρ) = .ok vs ∧ c.strict "app" vs = .ok v := by
  unfold Ctx.op.strictOp at e
  split at e
  · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e
  replace e := predicate_ok e
  rcases e1 : args.mapM (fun a => operand "app" (c.ev σ ρ a)) with _ | vs
  · rw [e1] at e; cases e
  rw [e1] at e
  exact ⟨vs, mapM_operand e1, e⟩

omit h in
theorem mapM_forced (c : Ctx) : ∀ {vs : List Val}, (∀ v ∈ vs, c.force v = pure v) → vs.mapM c.force = .ok vs
  | [], _ => rfl
  | v :: vs, hf => by
    rw [List.mapM_cons, hf v (.head _), mapM_forced c fun u hu => hf u (.tail _ hu)]; rfl

omit h in
theorem mapM_one {α β} {f : α → Ref.M β} {a : α} {vs : List β} (e : [a].mapM f = .ok vs) :
    ∃ va, f a = .ok va ∧ vs = [va] := by
  obtain ⟨hl, hv⟩ := mapM_getElem e
  match vs, hl with | [va], _ => exact ⟨va, hv 0 (by simp), rfl⟩

omit h in
theorem mapM_two {α β} {f : α → Ref.M β} {a b : α} {vs : List β} (e : [a, b].mapM f = .ok vs) :
    ∃ va vb, f a = .ok va ∧ f b = .ok vb ∧ vs = [va, vb] := by
  obtain ⟨hl, hv⟩ := mapM_getElem e
  match vs, hl with | [va, vb], _ => exact ⟨va, vb, hv 0 (by simp), hv 1 (by simp), rfl⟩

omit h in
/-- An operator ref takes strictly, but `app`, of arguments `force` leaves
alone: of their values. -/
theorem strictOp_vals {c : Ctx} {σ ρ o args v} (ho : o ≠ "app") (e : Ctx.op.strictOp c σ ρ o args = .ok v)
    (hf : ∀ a ∈ args, ∀ va, c.ev σ ρ a = .ok va → c.force va = pure va) :
    ∃ vs, args.mapM (c.ev σ ρ) = .ok vs ∧ c.strict o vs = .ok v := by
  obtain ⟨vs, e1, e2⟩ := strictOp_ok e
  replace e1 := mapM_operand e1
  refine ⟨vs, e1, ?_⟩
  rcases e2 with ⟨h', -⟩ | ⟨vs', e2, e3⟩
  · exact absurd h' ho
  obtain ⟨hl, hv⟩ := mapM_getElem e1
  rw [mapM_forced c fun u hu => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
    exact hf _ (List.getElem_mem (hl ▸ hi)) _ (hv i (hl ▸ hi))] at e2
  cases e2; exact e3

/-- A state of ref's stands for a moment of `den`'s: each variable it gives
for its element, under a prime the next state's, and, where it is not
primed, so is the moment and the next state stands for the next moment.
Primed, ref reads nothing primed (`x'`, `UNCHANGED` are `undef`), so the
moment may be either. -/
def StRep (M : Model U) (ι : _root_.String → U) : St → Moment U → Prop
  | .mk cur nxt p, m => (m.primed = true → p = true) ∧
    (∀ x v, (if p then nxt.bind (·.lookup x) else cur.lookup x) = some v → Rep M ι v (m.cur x)) ∧
    (p = false → ∀ t, nxt = some t → ∀ x v, t.lookup x = some v → Rep M ι v (m.nxt x))

omit h in
/-- The current state alone, of a state not primed. -/
theorem StRep.cur {σ m} (hs : StRep M ι σ m) (hp : σ.primed = false) :
    StRep M ι (.mk σ.cur (some []) false) m := by
  rcases σ with ⟨cur, nxt, p⟩
  cases hp
  exact ⟨hs.1, hs.2.1, fun _ t ht x v hv => by cases ht; cases hv⟩

/-- What `f[x \in Nat] == IF guard THEN a ELSE b` tests: `x = 0`, or `x < c` for a literal `c`. -/
inductive NatGuard
  | zero
  | lt (c : _root_.Nat)

/-- How far back `f` may be applied (`f[x - j]`, `1 <= j <= bound`): where the guard fails, `x >= bound`. -/
def NatGuard.bound : NatGuard → _root_.Nat
  | .zero => 1
  | .lt c => c

def NatGuard.expr (x : _root_.String) : NatGuard → Expr
  | .zero => .op "=" [.name x, .int 0]
  | .lt c => .op "<" [.name x, .int (c : _root_.Int)]

/-- `IF guard THEN a ELSE b`. -/
def natIf (x : _root_.String) (γ : NatGuard) (a b : Expr) : Expr := .op "IF" [γ.expr x, a, b]

/-- `f[x \in Nat] == IF guard THEN a ELSE b`, as ref parses it. -/
def natRec (f x : _root_.String) (γ : NatGuard) (a b : Expr) : Expr :=
  .bind .recfcn x (.name "Nat") (.letIn f [] (.name "$self") (natIf x γ a b))

omit h in
theorem natRec_inj {f y y' : _root_.String} {γ γ' : NatGuard} {a a' b b' : Expr}
    (e : natRec f y γ a b = natRec f y' γ' a' b') : y = y' ∧ γ = γ' ∧ a = a' ∧ b = b' := by
  simp only [natRec, natIf, Expr.bind.injEq, Expr.letIn.injEq, Expr.op.injEq, List.cons.injEq, and_true,
    true_and] at e
  obtain ⟨rfl, hg, rfl, rfl⟩ := e
  cases γ <;> cases γ' <;> simp_all [NatGuard.expr] <;> omega

/-- Whether `o`'s `i`th parameter is an operator, as `θ` has it. -/
def kindAt (θ : Kinds) (o : _root_.String) (i : _root_.Nat) : Bool := (θ o).getD i false

/-- Whether `o`'s `i`th parameter is an operator that may be set-valued, as `θ` has it. -/
def setAt (θ : Kinds) (o : _root_.String) (i : _root_.Nat) : Bool := kindAt θ o i && (θ.setPar o).getD i false

/-- The parameters of `ps` that are operators, as `ks` has them. -/
def opsIn : List _root_.String → List Bool → List _root_.String
  | p :: ps, k :: ks => if k then p :: opsIn ps ks else opsIn ps ks
  | _, _ => []

/-- What a call may pass as an operator: `LAMBDA`, or a name of `O`. -/
def opArgLike (O : List _root_.String) : Expr → Bool
  | .lambda .. => true
  | .name g => decide (g ∈ O)
  | _ => false

/-- An operator passed as an argument: `LAMBDA`, or the name of an
operator that is no set, recursive or not (a recursive one is the fixed point a call of it reads). It may take operators itself
(of any order): the callee applies its parameter to expressions only, as
TLA⁺ has them first-order, so such an operator's own operator parameters
are bound to expressions, and where it applies one, ref answers an error. -/
def OpArgOk (θ : Kinds) (R : List _root_.String) : Expr → Prop
  | .lambda ps _ => ps ≠ [] ∧ ∀ p ∈ ps, p ∉ reserved ∧ p ∉ R
  | .name g => g ∉ reserved ∧ g ∉ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"] ∧ g ∉ R ∧ θ.sets g = false
  | _ => False

/-- The operators `plain` reads: ref evaluates each from the values of its arguments alone. -/
def plainOps : List _root_.String :=
  ["{}", "<<>>", "+", "-", "*", "..", "\\cup", "\\cap", "\\", "\\div", "%", "DOMAIN", "UNION", "Len", "<", ">", "<=", ">="]

/-- Whether `e` is a set written out, `{e1, ..., en}`: ref evaluates it to a set, whatever `@` is bound to. -/
def isSetLit : Expr → Bool
  | .op "{}" _ => true
  | _ => false

/-- An expression of names, literals and `plainOps`, and `{x \in {e1, ..., en} : p}` of them: one that evaluates the same
where `@` is bound to a value and where it is not, as long as it does not name `@`. -/
def plain : Expr → Bool
  | .bool _ | .int _ | .str _ => true
  | .name x => x != "@"
  | .op o args => decide (o ∈ plainOps) && args.attach.all fun ⟨a, _⟩ => plain a
  | .bind .filter x s body => x != "@" && decide (x ∉ plainOps) && isSetLit s && plain s && plain body
  | _ => false

/-- Whether `e` is `@`. -/
def isAt : Expr → Bool
  | .name x => x == "@"
  | _ => false

omit h in
theorem eq_at {e : Expr} (h : isAt e = true) : e = .name "@" := by
  cases e <;> simp_all [isAt]

/-- The names ref's `EXCEPT` binds in the function it makes. -/
def exceptNames : List _root_.String := ["$k", "$v", "$f"]

/-- The names `\cdot`'s operands may mention where `cdotU` holds: reserved, clean, or bound neither as a definition nor as a
parameter of the module (`ModClean`). -/
def Kinds.ag (θ : Kinds) (y : _root_.String) : Bool := decide (y ∈ reserved) || θ.clean.contains y || !θ.bound.contains y

mutual
/-- The expressions the theorem covers, with `O` the operators in scope
and `R` the recursive functions (`f[x \in S] == e`, `f` applied in `e`):
literals, names (`BOOLEAN`, or bound to values or definitions, not
operators), the operators `coreOps`, operators defined by `LET` applied
to expressions, and the binders over a set but recursive functions and
`SelectSeq`; `\A`, `\E`, `CHOOSE` and `{e : x \in S}` over set
expressions too; recursive functions `f[x \in S] == e`, `f` applied in
`e`; `\A` and `\E` over all values of any other body of the fragment (`unread`: `ref` reads no
value of them, so what it finds of a connective of them, another side decides); `\A`, `\E` and `CHOOSE` over all values, whose body opens with `x \in S` or `x = e` (`unbound`, as
`unbindParts?` reads it: the quantifier over `S`, or `{e}`); `=` and `#` of tuples, records and functions of set expressions (`PartL`), and `\in`, `\notin` of one in
`{p1, ..., pn}` of them, a `\cup`, `\cap` or `\` of such sets (`PartSetE`), or `[A -> B]` of a set `B` of sets (`PartMemE`). A name bound is no recursive function's, as TLA⁺ has no
name bound twice. -/
inductive Core (θ : Kinds) : List _root_.String → List _root_.String → Expr → Prop
  | bool {O R} (b : Bool) : Core θ O R (.bool b)
  | int {O R} (k : _root_.Int) : Core θ O R (.int k)
  | str {O R} (s : _root_.String) : Core θ O R (.str s)
  | name {O R x} : x ∉ reserved → x ∉ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"] → x ∉ O → x ∉ R →
      Core θ O R (.name x)
  | op {O R o} {args : List Expr} : o ∈ coreOps → (∀ a ∈ args, Core θ O R a) → Core θ O R (.op o args)
  | call {O R o} {args : List Expr} : o ∈ O →
      (∀ j a, args[j]? = some a → opArgLike O a = false → kindAt θ o j = false → Core θ O R a) →
      (∀ j a, args[j]? = some a → opArgLike O a = false → kindAt θ o j = true → SetE θ O R a) →
      (∀ a ∈ args, ∀ g, a = .name g → opArgLike O a = false → g ∉ ["Nat", "Int", "STRING"] → Core θ O R a) →
      (∀ j ps b, args[j]? = some (.lambda ps b) → setAt θ o j = false → Core θ O R b) →
      (∀ j ps b, args[j]? = some (.lambda ps b) → setAt θ o j = true → SetE θ O R b) →
      (∀ j a, args[j]? = some a → opArgLike O a = true → kindAt θ o j = true ∧ OpArgOk θ R a) → o ∉ R →
      θ.sets o = false → (θ.cdotU = true → ∀ a ∈ args, opArgLike O a = false) → Core θ O R (.op o args)
  | bind {O R} {b : Binder} {x : _root_.String} {s body : Expr} : b ≠ .recfcn → b ≠ .select → x ∉ reserved →
      x ∉ R → Core θ O R s → Core θ O R body → Core θ O R (.bind b x s body)
  | select {O R} {x : _root_.String} {s body : Expr} : x ∉ reserved → x ∉ R → Core θ O R s → Core θ O R body →
      Core θ O R (.bind .select x s body)
  | quant {O R} {b : Binder} {x : _root_.String} {s body : Expr} : (b = .all ∨ b = .ex ∨ b = .choose ∨ b = .map) →
      x ∉ reserved → x ∉ R → SetE θ O R s → Core θ O R body → Core θ O R (.bind b x s body)
  | unbound {O R} {b : Binder} {x : _root_.String} {body S P : Expr} {el : Bool} :
      (b = .all ∨ b = .ex ∨ b = .choose) → x ∉ reserved → x ∉ R → unbindParts? b x body = some (S, el, P) →
      (el = true → SetE θ O R S) → (el = false → Core θ O R S) → Core θ O R P → Core θ O R body →
      Core θ O R (.bind b x (.name "$any") body)
  | unread {O R} {b : Binder} {x : _root_.String} {body : Expr} : (b = .all ∨ b = .ex) → x ∉ reserved → x ∉ R →
      unbindParts? b x body = none → Core θ O R body → Core θ O R (.bind b x (.name "$any") body)
  | fcnX {O R} {x : _root_.String} {Ss : List Expr} {body : Expr} : x ∉ reserved → x ∉ R →
      (∀ s ∈ Ss, Core θ O R s) → Core θ O R body → Core θ O R (.bind .fcn x (.op "\\X" Ss) body)
  | letIn {O R} {x : _root_.String} {d body : Expr} : x ∉ reserved → x ∉ R → Core θ O R d → Core θ O R body → θ.cdotU = false →
      Core θ O R (.letIn x [] d body)
  | letSet {O R} {x : _root_.String} {d body : Expr} : x ∉ reserved → x ∉ R → SetE θ O R d → Core θ (x :: O) R body → θ.cdotU = false →
      Core θ O R (.letIn x [] d body)
  | letFcn {O R} {x y : _root_.String} {s e body : Expr} : x ∉ reserved → θ.fcns x = true → x ∉ R → y ∉ reserved →
      y ∉ exceptNames → y ∉ R → SetE θ O R s → Core θ O R e → ¬ Mentions "$self" e → Core θ (x :: O) (x :: R) body → θ.cdotU = false →
      Core θ O R (.letIn x [] (.bind .fcn y s e) body)
  | prime {O R e} : Core θ O R e → Core θ O R (.op "'" [e])
  | enabled {O R y} : (θ.enab = true ∨ θ.deep = true) → Core θ O R y → Core θ O R (.op "ENABLED" [y])
  | unchanged {O R e} : Core θ O R e → Core θ O R (.op "UNCHANGED" [e])
  | cdot {O R a b} : (θ.enab = true ∨ θ.deep = true) → Core θ O R a → Core θ O R b → Core θ O R (.op "\\cdot" [a, b])
  /-- `A \cdot B` beside a recursive operator (`Kinds.cdotU`): the operands mention only names `Kinds.ag` allows. -/
  | cdotU {O R a b} : θ.cdotU = true → (∀ y, Mentions y a → θ.ag y = true) → (∀ y, Mentions y b → θ.ag y = true) →
      Core θ O R a → Core θ O R b → Core θ O R (.op "\\cdot" [a, b])
  | boxAct {O R a v} : Core θ O R a → Core θ O R v → Core θ O R (.op "[A]_" [a, v])
  | angleAct {O R a v} : Core θ O R a → Core θ O R v → Core θ O R (.op "<<A>>_" [a, v])
  | boxSet {O R a x} : Core θ O R a → x ∈ ["Nat", "Int", "STRING"] → Core θ O R (.op "[A]_" [a, .name x])
  | angleSet {O R a x} : Core θ O R a → x ∈ ["Nat", "Int", "STRING"] → Core θ O R (.op "<<A>>_" [a, .name x])
  | memSet {O R o a S} : (o = "\\in" ∨ o = "\\notin") → Core θ O R a → SetE θ O R S → Core θ O R (.op o [a, S])
  | subSet {O R a S} : SetE θ O R a → SetE θ O R S → Core θ O R (.op "\\subseteq" [a, S])
  | eqSet {O R o a b} : (o = "=" ∨ o = "#") → SetE θ O R a → SetE θ O R b → Core θ O R (.op o [a, b])
  | pre {O R o} {args : List Expr} : (o, args.length) ∈ preOps → (∀ a ∈ args, Core θ O R a) → Core θ O R (.op o args)
  | preSet {O R o a} : (o = "Cardinality" ∨ o = "IsFiniteSet" ∨ o = "PrintT") → SetE θ O R a → Core θ O R (.op o [a])
  | letOp {O R} {x : _root_.String} {ps : List _root_.String} {d body : Expr} : x ∉ reserved → ps ≠ [] →
      (∀ p ∈ ps, p ∉ reserved) → (∀ p ∈ ps, p ∉ R) → (∀ p ∈ opsIn ps (θ x), ∀ j, kindAt θ p j = false) →
      (∀ j p, ps[j]? = some p → setAt θ x j = true → θ.sets p = true ∧ θ.recs p = false) →
      (θ.sets x = false → Core θ (opsIn ps (θ x) ++ O) R d) → (θ.sets x = true → θ.recs x = false) →
      (θ.sets x = true → SetE θ (opsIn ps (θ x) ++ O) R d) → Core θ (x :: O) R body → θ.cdotU = false → Core θ O R (.letIn x ps d body)
  | record {O R} {fs : List (_root_.String × Expr)} : (∀ fe ∈ fs, Core θ O R fe.2) → Core θ O R (.record fs)
  | except {O R} {f : Expr} {us : List (List Expr × Expr)} : "@" ∉ R → Core θ O R f → (∀ q ∈ us, ∀ k ∈ q.1, Core θ O R k) →
      (∀ q ∈ us, Core θ O R q.2) → Core θ O R (.except f us)
  | case {O R} {arms : List (Expr × Expr)} {other : Option Expr} : (∀ a ∈ arms, Core θ O R a.1) →
      (∀ a ∈ arms, Core θ O R a.2) → (∀ o ∈ other, Core θ O R o) → Core θ O R (.case arms other)
  | recfcn {O R} {x f : _root_.String} {s b : Expr} : x ∉ reserved → x ∉ R → f ∉ reserved → θ.fcns f = false → Core θ O R s →
      Core θ (f :: O) (f :: R) b → θ.flat = false → θ.cdotU = false → Core θ O R (.bind .recfcn x s (.letIn f [] (.name "$self") b))
  | recfcnSet {O R} {x f : _root_.String} {s b : Expr} : x ∉ reserved → x ∉ R → f ∉ reserved → θ.fcns f = false → SetE θ O R s →
      (Expr.letIn f [] (.name "$self") b).byPred x = false →
      Core θ (f :: O) (f :: R) b → θ.flat = false → θ.cdotU = false → Core θ O R (.bind .recfcn x s (.letIn f [] (.name "$self") b))
  | appSelf {O R f a} : f ∈ O → f ∈ R → θ.fcns f = false → Core θ O R a → Core θ O R (.op "app" [.name f, a])
  | appFcn {O R f a} : FcnE θ O R f → Core θ O R a → Core θ O R (.op "app" [f, a])
  | eqFcn {O R o a b} : (o = "=" ∨ o = "#") → FcnE θ O R a → FcnE θ O R b → Core θ O R (.op o [a, b])
  | eqPart {O R o a b} : (o = "=" ∨ o = "#") → PartL θ O R a → PartL θ O R b → Core θ O R (.op o [a, b])
  | memPart {O R o a S} : (o = "\\in" ∨ o = "\\notin") → PartE θ O R a → PartMemE θ O R S →
      Core θ O R (.op o [a, S])
  | eqSets {O R o a b} : (o = "=" ∨ o = "#") → SetsE θ O R a → SetsE θ O R b → Core θ O R (.op o [a, b])
  | appMap {O R} {x : _root_.String} {s body a : Expr} : x ∉ reserved → x ∉ R → SetE θ O R s → Core θ O R body →
      ¬ Mentions "$self" body → Core θ O R a → Core θ O R (.op "app" [.bind .fcn x s body, a])
  | letRecNat {O R} {f x : _root_.String} {γ : NatGuard} {a b body : Expr} : f ∉ reserved → θ.fcns f = false → x ∉ reserved →
      x ∉ R → x ≠ f →
      Core θ (f :: O) (f :: R) (natIf x γ a b) → PredOnly f x 0 a → PredOnly f x γ.bound b →
      Core θ (f :: O) (f :: R) body → θ.flat = false → θ.cdotU = false → Core θ O R (.letIn f [] (natRec f x γ a b) body)

/-- The functions ref may keep unevaluated, of the fragment: one `Core` gives, a definition
`f == [x \in S |-> e]` (`θ.fcns`), or one of them `EXCEPT`ed. Where ref answers, the function is
written out or kept unevaluated (`FcnValRep`). -/
inductive FcnE (θ : Kinds) : List _root_.String → List _root_.String → Expr → Prop
  | core {O R e} : Core θ O R e → FcnE θ O R e
  | name {O R f} : f ∈ O → f ∈ R → θ.fcns f = true → FcnE θ O R (.name f)
  | lit {O R} {x : _root_.String} {s e : Expr} : x ∉ reserved → x ∉ exceptNames → x ∉ R → SetE θ O R s → Core θ O R e →
      ¬ Mentions "$self" e → FcnE θ O R (.bind .fcn x s e)
  | except {O R} {f : Expr} {us : List (List Expr × Expr)} : "@" ∉ R → FcnE θ O R f → (∀ q ∈ us, q.1 ≠ []) →
      (∀ q ∈ us, ∀ k ∈ q.1, Core θ O R k) → (∀ q ∈ us, Core θ O R q.2) → FcnE θ O R (.except f us)

/-- The tuples, records and functions `[x \in S |-> e]` of set expressions (`S` of `Core`): ref writes
out the function and keeps a member unevaluated where the set is (`PartRep`). Where every member is
of `Core`, `Core` has it too. -/
inductive PartE (θ : Kinds) : List _root_.String → List _root_.String → Expr → Prop
  | tuple {O R} {bs : List Expr} : (∀ b ∈ bs, SetE θ O R b) → PartE θ O R (.op "<<>>" bs)
  | record {O R} {fs : List (_root_.String × Expr)} : (∀ fe ∈ fs, SetE θ O R fe.2) → PartE θ O R (.record fs)
  | fcn {O R} {x : _root_.String} {s body : Expr} : x ∉ reserved → x ∉ R → Core θ O R s → SetE θ O R body →
      PartE θ O R (.bind .fcn x s body)
  /-- `[f EXCEPT ![k] = c]` of one of them, `c` a set expression that does not name `@`. -/
  | except {O R} {f k c : Expr} : PartE θ O R f → Core θ O R k → SetE θ O R c → plain c = true →
      PartE θ O R (.except f [([k], c)])
  | letOp {O R} {x : _root_.String} {ps : List _root_.String} {d body : Expr} : x ∉ reserved → ps ≠ [] →
      (∀ p ∈ ps, p ∉ reserved) → (∀ p ∈ ps, p ∉ R) → (∀ p ∈ opsIn ps (θ x), ∀ j, kindAt θ p j = false) →
      (∀ j p, ps[j]? = some p → setAt θ x j = true → θ.sets p = true ∧ θ.recs p = false) →
      (θ.sets x = false → Core θ (opsIn ps (θ x) ++ O) R d) → (θ.sets x = true → θ.recs x = false) →
      (θ.sets x = true → SetE θ (opsIn ps (θ x) ++ O) R d) → PartE θ (x :: O) R body → θ.cdotU = false → PartE θ O R (.letIn x ps d body)
  /-- `[f EXCEPT ![k] = @]`: the function again. -/
  | exceptAt {O R} {f k : Expr} : PartE θ O R f → Core θ O R k → PartE θ O R (.except f [([k], .name "@")])

/-- The tuples, records and functions of set expressions, compared: `PartE`, or a function `[x \in S |-> e]`
of set expressions `S` and `e` that ref keeps unevaluated where `S` is a set it does not enumerate (`Nat`,
`SUBSET T`), as `[i \in Nat |-> SUBSET {i}]`, which `=` finds apart from a function written out (`PartValRep`). -/
inductive PartL (θ : Kinds) : List _root_.String → List _root_.String → Expr → Prop
  | part {O R e} : PartE θ O R e → PartL θ O R e
  | fcn {O R} {x : _root_.String} {s body : Expr} : x ∉ reserved → x ∉ R → SetE θ O R s → SetE θ O R body →
      PartL θ O R (.bind .fcn x s body)

/-- The sets of tuples, records and functions of set expressions that ref enumerates: `{p1, ..., pn}`, or the
`\cup`, `\cap` or `\` of two of them. Their members stand for the members of a set of functions (`PartsRep`). -/
inductive PartSetE (θ : Kinds) : List _root_.String → List _root_.String → Expr → Prop
  | enum {O R} {bs : List Expr} : (∀ b ∈ bs, PartE θ O R b) → PartSetE θ O R (.op "{}" bs)
  | cup {O R} {a b : Expr} : PartSetE θ O R a → PartSetE θ O R b → PartSetE θ O R (.op "\\cup" [a, b])
  | cap {O R} {a b : Expr} : PartSetE θ O R a → PartSetE θ O R b → PartSetE θ O R (.op "\\cap" [a, b])
  | minus {O R} {a b : Expr} : PartSetE θ O R a → PartSetE θ O R b → PartSetE θ O R (.op "\\" [a, b])

/-- `[A -> B]` of an enumerated `A` and a set `B` of sets, or `Seq(B)`, which ref may keep unevaluated and
asks `\in` of a value standing for a set (`SetMemRep`): `B` a ground set (`Core`) or `SUBSET T` of a set expression `T`, as `<<SUBSET {n}>> \in [{1} -> SUBSET (SUBSET {n, 2})]`. -/
inductive PartFunE (θ : Kinds) : List _root_.String → List _root_.String → Expr → Prop
  | funCore {O R a b} : SetE θ O R a → Core θ O R b → PartFunE θ O R (.op "->" [a, b])
  | funSubset {O R a t} : SetE θ O R a → SetE θ O R t → PartFunE θ O R (.op "->" [a, .op "SUBSET" [t]])
  | seqCore {O R b} : Core θ O R b → PartFunE θ O R (.op "Seq" [b])
  | seqSubset {O R t} : SetE θ O R t → PartFunE θ O R (.op "Seq" [.op "SUBSET" [t]])

/-- The sets a tuple, record or function of set expressions is asked `\in` of: those ref enumerates
(`PartSetE`), a set of functions ref may keep unevaluated (`PartFunE`), or the `\cap` or `\` of an enumerated set with
one, which ref enumerates as it does a `\cap` or `\` of two enumerated sets, asking the second `\in`. -/
inductive PartMemE (θ : Kinds) : List _root_.String → List _root_.String → Expr → Prop
  | sets {O R S} : PartSetE θ O R S → PartMemE θ O R S
  | fun {O R S} : PartFunE θ O R S → PartMemE θ O R S
  | capFun {O R a b} : PartSetE θ O R a → PartFunE θ O R b → PartMemE θ O R (.op "\\cap" [a, b])
  | minusFun {O R a b} : PartSetE θ O R a → PartFunE θ O R b → PartMemE θ O R (.op "\\" [a, b])

/-- `{S1, ..., Sn}` of set expressions: ref enumerates the set of sets, and keeps a member unevaluated where it is
a set it does not enumerate (`SetsRep`). Where every member is of `Core`, `Core` has it too. -/
inductive SetsE (θ : Kinds) : List _root_.String → List _root_.String → Expr → Prop
  | lit {O R} {bs : List Expr} : (∀ b ∈ bs, SetE θ O R b) → SetsE θ O R (.op "{}" bs)
  | map {O R} {x : _root_.String} {s b : Expr} : x ∉ reserved → x ∉ R → SetE θ O R s → SetE θ O R b →
      SetsE θ O R (.bind .map x s b)

/-- The set expressions ref may keep unevaluated, of leaves `Core`: `Nat`,
`Int`, `SUBSET`, `Seq`, `[A -> B]`, `\X`, record sets, and
names, of definitions of set expressions too, primed or not, `LET`
of a set expression, `UNION` of a set expression (`SUBSET S`, `a \cup b`, a definition's set,
where ref enumerates it) and `DOMAIN [x \in S |-> e]`. -/
inductive SetE (θ : Kinds) : List _root_.String → List _root_.String → Expr → Prop
  | core {O R e} : Core θ O R e → SetE θ O R e
  | name {O R x} : x ∉ reserved → x ∉ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"] → x ∉ R → SetE θ O R (.name x)
  | nat {O R} : SetE θ O R (.name "Nat")
  | int {O R} : SetE θ O R (.name "Int")
  | string {O R} : SetE θ O R (.name "STRING")
  | subset {O R a} : SetE θ O R a → SetE θ O R (.op "SUBSET" [a])
  | seq {O R a} : SetE θ O R a → SetE θ O R (.op "Seq" [a])
  | funSet {O R a b} : SetE θ O R a → SetE θ O R b → SetE θ O R (.op "->" [a, b])
  | product {O R} {args : List Expr} : (∀ a ∈ args, SetE θ O R a) → SetE θ O R (.op "\\X" args)
  | recordSet {O R} {fs : List (_root_.String × Expr)} : (∀ fe ∈ fs, SetE θ O R fe.2) → SetE θ O R (.recordSet fs)
  | setBin {O R o a b} : o ∈ ["\\cup", "\\cap", "\\"] → SetE θ O R a → SetE θ O R b → SetE θ O R (.op o [a, b])
  | filter {O R x s p} : x ∉ reserved → x ∉ R → SetE θ O R s → Core θ O R p → SetE θ O R (.bind .filter x s p)
  | ite {O R p a b} : Core θ O R p → SetE θ O R a → SetE θ O R b → SetE θ O R (.op "IF" [p, a, b])
  | case {O R} {arms : List (Expr × Expr)} {other : Option Expr} : (∀ a ∈ arms, Core θ O R a.1) →
      (∀ a ∈ arms, SetE θ O R a.2) → (∀ o ∈ other, SetE θ O R o) → SetE θ O R (.case arms other)
  | call {O R o} {args : List Expr} : o ∈ O →
      (∀ j a, args[j]? = some a → opArgLike O a = false → kindAt θ o j = false → Core θ O R a) →
      (∀ j a, args[j]? = some a → opArgLike O a = false → kindAt θ o j = true → SetE θ O R a) →
      (∀ a ∈ args, ∀ g, a = .name g → opArgLike O a = false → g ∉ ["Nat", "Int", "STRING"] → Core θ O R a) →
      (∀ j ps b, args[j]? = some (.lambda ps b) → setAt θ o j = false → Core θ O R b) →
      (∀ j ps b, args[j]? = some (.lambda ps b) → setAt θ o j = true → SetE θ O R b) →
      (∀ j a, args[j]? = some a → opArgLike O a = true → kindAt θ o j = true ∧ OpArgOk θ R a) → o ∉ R →
      (θ.cdotU = true → ∀ a ∈ args, opArgLike O a = false) → SetE θ O R (.op o args)
  | unionMap {O R x s b} : x ∉ reserved → x ∉ R → SetE θ O R s → SetE θ O R b →
      SetE θ O R (.op "UNION" [.bind .map x s b])
  | unionEnum {O R} {bs : List Expr} : (∀ b ∈ bs, SetE θ O R b) → SetE θ O R (.op "UNION" [.op "{}" bs])
  | unionSet {O R a} : SetE θ O R a → SetE θ O R (.op "UNION" [a])
  | domFcn {O R f} : FcnE θ O R f → SetE θ O R (.op "DOMAIN" [f])
  | domMap {O R} {x : _root_.String} {s body : Expr} : x ∉ reserved → x ∉ R → SetE θ O R s → Core θ O R body →
      SetE θ O R (.op "DOMAIN" [.bind .fcn x s body])
  | mapApp {O R} {x : _root_.String} {s body a : Expr} : x ∉ reserved → x ∉ R → SetE θ O R s → SetE θ O R body →
      ¬ Mentions "$self" body → Core θ O R a → SetE θ O R (.op "app" [.bind .fcn x s body, a])
  | recApp {O R} {fs : List (_root_.String × Expr)} {a : Expr} : (∀ fe ∈ fs, SetE θ O R fe.2) → Core θ O R a →
      SetE θ O R (.op "app" [.record fs, a])
  | tupleApp {O R} {bs : List Expr} {a : Expr} : (∀ b ∈ bs, SetE θ O R b) → Core θ O R a →
      SetE θ O R (.op "app" [.op "<<>>" bs, a])
  | exceptApp {O R} {f k c a : Expr} : PartE θ O R f → Core θ O R k → SetE θ O R c → plain c = true → Core θ O R a →
      SetE θ O R (.op "app" [.except f [([k], c)], a])
  | exceptAtApp {O R} {f k a : Expr} : PartE θ O R f → Core θ O R k → Core θ O R a →
      SetE θ O R (.op "app" [.except f [([k], .name "@")], a])
  | prime {O R e} : SetE θ O R e → SetE θ O R (.op "'" [e])
  | letIn {O R} {x : _root_.String} {d body : Expr} : x ∉ reserved → x ∉ R → Core θ O R d → SetE θ O R body → θ.cdotU = false →
      SetE θ O R (.letIn x [] d body)
  | letSet {O R} {x : _root_.String} {d body : Expr} : x ∉ reserved → x ∉ R → SetE θ O R d →
      SetE θ (x :: O) R body → θ.cdotU = false → SetE θ O R (.letIn x [] d body)
  | letOp {O R} {x : _root_.String} {ps : List _root_.String} {d body : Expr} : x ∉ reserved → ps ≠ [] →
      (∀ p ∈ ps, p ∉ reserved) → (∀ p ∈ ps, p ∉ R) → (∀ p ∈ opsIn ps (θ x), ∀ j, kindAt θ p j = false) →
      (∀ j p, ps[j]? = some p → setAt θ x j = true → θ.sets p = true ∧ θ.recs p = false) →
      (θ.sets x = false → Core θ (opsIn ps (θ x) ++ O) R d) → (θ.sets x = true → θ.recs x = false) →
      (θ.sets x = true → SetE θ (opsIn ps (θ x) ++ O) R d) → SetE θ (x :: O) R body → θ.cdotU = false → SetE θ O R (.letIn x ps d body)
end

/-- What a call of `o` asks of the lambdas it passes: a body `Core`, a set expression where the parameter may be set-valued
(`setAt`). -/
def LamFit (θ : Kinds) (O R : List _root_.String) (o : _root_.String) (args : List Expr) : Prop :=
  (∀ j ps b, args[j]? = some (.lambda ps b) → setAt θ o j = false → Core θ O R b) ∧
  (∀ j ps b, args[j]? = some (.lambda ps b) → setAt θ o j = true → SetE θ O R b)

/-- What a call of `o` asks of its arguments that are no operators: an expression `Core` where `o`'s parameter
is none (`kindAt`), a set expression where it is one (bound as a set, in `O` in the body), and a name `Core`. -/
def ArgFit (θ : Kinds) (O R : List _root_.String) (o : _root_.String) (args : List Expr) : Prop :=
  (∀ j a, args[j]? = some a → opArgLike O a = false → kindAt θ o j = false → Core θ O R a) ∧
  (∀ j a, args[j]? = some a → opArgLike O a = false → kindAt θ o j = true → SetE θ O R a) ∧
  (∀ a ∈ args, ∀ g, a = .name g → opArgLike O a = false → g ∉ ["Nat", "Int", "STRING"] → Core θ O R a)

omit h in
theorem LamFit.of_core {θ O R o} {args : List Expr} (hs : ∀ j, j < args.length → setAt θ o j = false)
    (hl : ∀ a ∈ args, ∀ ps b, a = .lambda ps b → Core θ O R b) : LamFit θ O R o args :=
  ⟨fun _ ps b hj _ => hl _ (List.mem_of_getElem? hj) ps b rfl, fun j _ _ hj h' => absurd (hs j (List.getElem?_eq_some_iff.1 hj).1) (by simp [h'])⟩

omit h in
theorem ArgFit.of_core {θ O R o} {args : List Expr} (ha : ∀ a ∈ args, opArgLike O a = false → Core θ O R a) :
    ArgFit θ O R o args :=
  ⟨fun _ a hj hla _ => ha a (List.mem_of_getElem? hj) hla, fun _ a hj hla _ => .core (ha a (List.mem_of_getElem? hj) hla),
    fun a hm _ _ hla _ => ha a hm hla⟩

/-- The set expressions whose value pins the set, as a recursive
operator's body must for finite expansion to fix its calls: `Core`,
`SUBSET` of `Core`, `IF` of two, and calls of recursive operators that
are sets (whose bodies are such, `OpBody`). -/
inductive FinSet (θ : Kinds) : List _root_.String → List _root_.String → Expr → Prop
  | core {O R e} : Core θ O R e → FinSet θ O R e
  | subset {O R a} : Core θ O R a → FinSet θ O R (.op "SUBSET" [a])
  | ite {O R p a b} : Core θ O R p → FinSet θ O R a → FinSet θ O R b → FinSet θ O R (.op "IF" [p, a, b])
  | call {O R o} {args : List Expr} : o ∈ O → (∀ a ∈ args, opArgLike O a = false → Core θ O R a) →
      (∀ j, j < args.length → setAt θ o j = false) → (∀ a ∈ args, ∀ ps b, a = .lambda ps b → Core θ O R b) →
      (∀ j a, args[j]? = some a → opArgLike O a = true → kindAt θ o j = true ∧ OpArgOk θ R a) → o ∉ R →
      θ.sets o = true → θ.recs o = true → (θ.cdotU = true → ∀ a ∈ args, opArgLike O a = false) → FinSet θ O R (.op o args)

omit h in
theorem FinSet.setE {θ O R e} : FinSet θ O R e → SetE θ O R e
  | .core c => .core c
  | .subset c => .subset (.core c)
  | .ite cp ca cb => .ite cp ca.setE cb.setE
  | .call ho ha hs hl hk hR _ _ hna => .call ho
    (fun j a hj hla _ => ha a (List.mem_of_getElem? hj) hla)
    (fun j a hj hla _ => .core (ha a (List.mem_of_getElem? hj) hla))
    (fun a hm g _ hla _ => ha a hm hla)
    (fun j ps b hj _ => hl _ (List.mem_of_getElem? hj) ps b rfl)
    (fun j ps b hj h' => absurd (hs j (List.getElem?_eq_some_iff.1 hj).1) (by simp [h'])) hk hR hna

/-- An operator `x`'s body `d` of the fragment: a set expression where `θ`
has `x` a set, `FinSet` where it is recursive too, else `Core`. -/
def OpBody (θ : Kinds) (x : _root_.String) (O R : List _root_.String) (d : Expr) : Prop :=
  if θ.sets x then SetE θ O R d ∧ (θ.recs x = true → FinSet θ O R d) else Core θ O R d

omit h in
theorem OpBody.of_core {θ x O R d} (c : Core θ O R d) : OpBody θ x O R d := by
  unfold OpBody; split
  · exact ⟨.core c, fun _ => .core c⟩
  · exact c

omit h in
theorem OpBody.core {θ x O R d} (c : OpBody θ x O R d) (hx : θ.sets x = false) : Core θ O R d := by
  unfold OpBody at c; simpa [hx] using c

omit h in
/-- A body that is `Core` where the operator is no set, and a set expression where it is one (no recursive). -/
theorem OpBody.mk {θ x O R d} (hc : θ.sets x = false → Core θ O R d) (hr : θ.sets x = true → θ.recs x = false)
    (hs : θ.sets x = true → SetE θ O R d) : OpBody θ x O R d := by
  unfold OpBody
  cases hx : θ.sets x
  · exact hc hx
  · exact ⟨hs hx, fun h => absurd (hr hx) (by simp [h])⟩

omit h in
theorem OpBody.setE {θ x O R d} (c : OpBody θ x O R d) : SetE θ O R d := by
  unfold OpBody at c; split at c
  · exact c.1
  · exact .core c

omit h in
theorem OpBody.fin {θ x O R d} (c : OpBody θ x O R d) (hs : θ.sets x = true) (hr : θ.recs x = true) :
    FinSet θ O R d := by
  unfold OpBody at c; simp only [hs, ↓reduceIte] at c; exact c.2 hr

omit h in
theorem OpBody.finSet {θ x O R d} (c : OpBody θ x O R d) (hr : θ.recs x = true) : FinSet θ O R d := by
  cases hs : θ.sets x
  · exact .core (c.core hs)
  · exact c.fin hs hr

omit h in
/-- `Nat`, `Int` and `STRING`, the subscripts of `Core.boxSet`, are set expressions. -/
theorem SetE.builtin {θ O R x} (hx : x ∈ ["Nat", "Int", "STRING"]) : SetE θ O R (.name x) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact .nat
  · exact .int
  · exact .string

/-- What `LET f[x \in Nat] == IF x = 0 THEN a ELSE b` (or `IF x < c`) asks of `f`, `x`,
`a` and `b`: `f` applied in `a` nowhere, in `b` only at `x - j`, `1 <= j <= c` (`c = 1` for `x = 0`). -/
structure NatRecOk (θ : Kinds) (O R : List _root_.String) (f x : _root_.String) (γ : NatGuard) (a b : Expr) : Prop where
  hf : f ∉ reserved
  hfc : θ.fcns f = false
  flat : θ.flat = false
  cdotU : θ.cdotU = false
  hx : x ∉ reserved
  hxR : x ∉ R
  hxf : x ≠ f
  core : Core θ (f :: O) (f :: R) (natIf x γ a b)
  pa : PredOnly f x 0 a
  pb : PredOnly f x γ.bound b

/-- What `f == [x \in S |-> e]` asks of `x`, `S` and `e`, for ref to keep the function unevaluated over a
set it does not enumerate: `x` is none of ref's `EXCEPT` binds (`exceptNames`: ref's `EXCEPT` would read
`$k` as its key, which no TLA⁺ name is), and `e` does not mention `$self`, which ref binds to the function
as it applies it. -/
structure FcnLit (θ : Kinds) (O R : List _root_.String) (x : _root_.String) (s e : Expr) : Prop where
  hx : x ∉ reserved
  hxk : x ∉ exceptNames
  hxR : x ∉ R
  cs : SetE θ O R s
  cb : Core θ O R e
  hself : ¬ Mentions "$self" e

/-- A module's definitions `Δ`, as ref has them (`mkWorld`: constants'
values, definitions and operators closed but for `Δ`), each standing for
what scope `Δ'` gives it, to depth `N`; `OD` the operators', `RD` the
recursive functions' and, not operators, the definitions the fragment
does not read, as a specification's temporal formula, whose meaning is
any. `Δ'` gives the names ref reserves what the prelude does, as `sem`'s
scope does. An operator stands for one that satisfies its definition,
or, recursive, `T` its body's meaning of an operator for itself, for one
with the values `N` expansions fix (`fixedAt`); and for each `j < N`, of
each operator with the values `j` expansions fix, the body means in a
scope of depth `j` what `T` gives of it. -/
def DefsRep (M : Model U) (ι : _root_.String → U) (θ : Kinds) (Δ : Env) (N : _root_.Nat) (Δ' : Scope U)
    (OD RD : List _root_.String) : Prop :=
  (∀ o ∈ reserved, Δ.lookup o = none ∧ Δ'.lookup o = M.preludeScope.lookup o) ∧ (∀ x ∈ OD, x ∉ reserved) ∧
  ∀ x ∉ reserved, (Δ.lookup x = none ∧ Δ'.lookup x = none ∧ x ∉ OD) ∨
    (∃ v u, Δ.lookup x = some (.val v) ∧ Δ'.lookup x = some (.exp fun _ => u) ∧ Rep M ι v u ∧ x ∉ RD) ∨
    (∃ d, Δ.lookup x = some (.expr d []) ∧ Δ'.lookup x = some (.exp (M.den Δ' d)) ∧ Core θ OD RD d ∧ x ∉ RD) ∨
    (∃ ps d G, Δ.lookup x = some (.op ps d []) ∧ Δ'.lookup x = some (.op G) ∧
      ((∀ as, G as = M.den (M.bindParams ps as ++ Δ') d) ∨
        ((θ.recs x = true ∧ cyclic? Δ x = true) ∧
          ∃ (i : _root_.Nat) (T : (_root_.Nat × List (Arg U) × Moment U → U) → _root_.Nat × List (Arg U) × Moment U → U) (H : _root_.Nat × List (Arg U) × Moment U → U),
          (∀ a, G a.1 a.2 = H (i, a)) ∧
          (∀ a, M.den (M.bindParams ps a.1 ++ Δ') d a.2 = T H (i, a)) ∧
          (∀ b v, fixedAt T N b = some v → H b = v) ∧
          ∀ j, j < N → ∀ H' : _root_.Nat × List (Arg U) × Moment U → U, (∀ b v, fixedAt T j b = some v → H' b = v) →
            ∃ Δ'', DefsRep M ι θ Δ j Δ'' OD RD ∧ ∀ a, M.den (M.bindParams ps a.1 ++ Δ'') d a.2 = T H' (i, a))) ∧
      ps ≠ [] ∧
      (∀ p ∈ ps, p ∉ reserved) ∧ (∀ p ∈ ps, p ∉ RD) ∧ (∀ p ∈ opsIn ps (θ x), ∀ j, kindAt θ p j = false) ∧
      (∀ j p, ps[j]? = some p → setAt θ x j = true → θ.sets p = true ∧ θ.recs p = false) ∧
      OpBody θ x (opsIn ps (θ x) ++ OD) RD d ∧ x ∈ OD) ∨
    (∃ d, Δ.lookup x = some (.expr d []) ∧ Δ'.lookup x = some (.exp (M.den Δ' d)) ∧ SetE θ OD RD d ∧ x ∈ OD ∧
      x ∉ RD) ∨
    (∃ y γ a b, Δ.lookup x = some (.expr (natRec x y γ a b) []) ∧ Δ'.lookup x = some (.exp (M.den Δ' (natRec x y γ a b))) ∧
      NatRecOk θ OD RD x y γ a b ∧ x ∈ OD ∧ x ∈ RD) ∨
    (∃ d, (Δ.lookup x = some (.expr d []) ∨ ∃ ps, Δ.lookup x = some (.op ps d [])) ∧
      (x ∈ OD → ∃ ps, ps ≠ [] ∧ Δ.lookup x = some (.op ps d [])) ∧ x ∈ RD) ∨
    (∃ y s e, Δ.lookup x = some (.expr (.bind .fcn y s e) []) ∧
      Δ'.lookup x = some (.exp (M.den Δ' (.bind .fcn y s e))) ∧ FcnLit θ OD RD y s e ∧ θ.fcns x = true ∧
      x ∈ OD ∧ x ∈ RD)
termination_by N

omit h in
/-- `DefsRep` to a depth holds to a lesser one. -/
theorem DefsRep.mono {N N' : _root_.Nat} {Δ' : Scope U} {OD RD : List _root_.String}
    (hD : DefsRep M ι θ Δ N Δ' OD RD) (hN : N' ≤ N) : DefsRep M ι θ Δ N' Δ' OD RD := by
  rw [DefsRep.eq_1] at hD ⊢
  refine ⟨hD.1, hD.2.1, fun x hx => ?_⟩
  rcases hD.2.2 x hx with h0 | h0 | h0 | ⟨ps, d, G, h1, h2, hG, rest⟩ | h0 | h0 | h0 | h0
  · exact .inl h0
  · exact .inr (.inl h0)
  · exact .inr (.inr (.inl h0))
  · refine .inr (.inr (.inr (.inl ⟨ps, d, G, h1, h2, hG.imp id fun ⟨hr, i, T, H, hG, hT, hf, hv⟩ =>
      ⟨hr, i, T, H, hG, hT, fun b v e => hf b v (fixedAt_le hN e), fun j hj => hv j (by omega)⟩, rest⟩)))
  · exact .inr (.inr (.inr (.inr (.inl h0))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h0)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h0))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h0))))))

omit h in
/-- `DefsRep` reads `Δ` only through its lookups. -/
theorem DefsRep.congr {Δ₁ Δ₂ : Env} (hl : ∀ x, Δ₁.lookup x = Δ₂.lookup x) :
    ∀ {N : _root_.Nat} {Δ' : Scope U} {OD RD : List _root_.String},
    DefsRep M ι θ Δ₁ N Δ' OD RD → DefsRep M ι θ Δ₂ N Δ' OD RD
  | N, Δ', OD, RD, hD => by
    rw [DefsRep.eq_1] at hD ⊢
    simp only [hl] at hD ⊢
    refine ⟨hD.1, hD.2.1, fun x hx => ?_⟩
    rcases hD.2.2 x hx with h0 | h0 | h0 | ⟨ps, d, G, h1, h2, hG, rest⟩ | h0 | h0 | h0 | h0
    · exact .inl h0
    · exact .inr (.inl h0)
    · exact .inr (.inr (.inl h0))
    · refine .inr (.inr (.inr (.inl ⟨ps, d, G, h1, h2, hG.imp id fun ⟨hr, i, T, H, hG, hT, hf, hv⟩ =>
        ⟨⟨hr.1, cyclic?_congr hl ▸ hr.2⟩, i, T, H, hG, hT, hf, fun j hj G' hG' => ?_⟩, rest⟩)))
      obtain ⟨Δ'', hD'', e⟩ := hv j hj G' hG'
      exact ⟨Δ'', DefsRep.congr hl hD'', e⟩
    · exact .inr (.inr (.inr (.inr (.inl h0))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h0)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h0))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h0))))))
termination_by N => N

/-- A function ref keeps unevaluated, `L`, stands for `F` to depth `N`:
where ref applies it, below that depth, to a value written its one way,
it gives `F`'s value there. -/
def FcnRep (M : Model U) (ι : _root_.String → U) (w : World) (N : _root_.Nat) (L : Val) (F : U) : Prop :=
  ∀ k < N, ∀ a A r, Canon a → Rep M ι a A → (tie Oracle.exec w k).app L a = .ok r → Rep M ι r (M.fapply F A)

omit h in
theorem FcnRep.mono {w N N' L F} (hf : FcnRep M ι w N L F) (hN : N' ≤ N) : FcnRep M ι w N' L F :=
  fun k hk => hf k (by omega)

omit h in
/-- Arguments `as` an operator of parameter kinds `ks` may be given: an
expression where the parameter is not an operator. -/
def Fits (ks : List Bool) (as : List (Arg U)) : Prop :=
  ∀ j a, as[j]? = some a → ks.getD j false = false → ∃ e, a = .exp e

/-- What an operator bound to `.op ps d ρ₀` stands for, `G`: its body's
meaning of arguments that fit its parameters' kinds `ks`; or, of the
module and recursive, as `DefsRep` has it. -/
def OpMeans (M : Model U) (ι : _root_.String → U) (θ : Kinds) (Δ : Env) (N : _root_.Nat)
    (ps : List _root_.String) (ks : List Bool) (d : Expr) (OB : List _root_.String) (ρ₀ : Env) (ρ₀' : Scope U)
    (O₀ R₀ : List _root_.String) (G : List (Arg U) → Exp U) : Prop :=
  (∀ as, Fits ks as → G as = M.den (M.bindParams ps as ++ ρ₀') d) ∨
    (ρ₀ = [] ∧ (∃ y, θ.recs y = true ∧ cyclic? Δ y = true ∧ Δ.lookup y = some (.op ps d [])) ∧ FinSet θ OB R₀ d ∧
      ∃ (i : _root_.Nat) (T : (_root_.Nat × List (Arg U) × Moment U → U) → _root_.Nat × List (Arg U) × Moment U → U) (H : _root_.Nat × List (Arg U) × Moment U → U),
      (∀ a, Fits ks a.1 → G a.1 a.2 = H (i, a)) ∧
      (∀ a, M.den (M.bindParams ps a.1 ++ ρ₀') d a.2 = T H (i, a)) ∧
      (∀ b v, fixedAt T N b = some v → H b = v) ∧
      ∀ j, j < N → ∀ H' : _root_.Nat × List (Arg U) × Moment U → U, (∀ b v, fixedAt T j b = some v → H' b = v) →
        ∃ Δ'', DefsRep M ι θ Δ j Δ'' O₀ R₀ ∧ ∀ a, M.den (M.bindParams ps a.1 ++ Δ'') d a.2 = T H' (i, a))

omit h in
theorem OpMeans.mono {N N' ps ks d OB ρ₀ ρ₀' O₀ R₀} {G : List (Arg U) → Exp U}
    (hm : OpMeans M ι θ Δ N ps ks d OB ρ₀ ρ₀' O₀ R₀ G) (hN : N' ≤ N) : OpMeans M ι θ Δ N' ps ks d OB ρ₀ ρ₀' O₀ R₀ G :=
  hm.imp id fun ⟨h0, hr, hfin, i, T, H, hG, hT, hf, hv⟩ =>
    ⟨h0, hr, hfin, i, T, H, hG, hT, fun b v e => hf b v (fixedAt_le hN e), fun j hj => hv j (by omega)⟩

/-- `y` is read by the module's definition of `x`: a definition's body mentions it (an operator's parameters too, which
makes `Step` a little more than what is read, and so what follows a little safer). -/
def Step (Δ : Env) (x y : _root_.String) : Prop :=
  (∃ d, Δ.lookup x = some (.expr d []) ∧ Mentions y d) ∨ (∃ ps d, Δ.lookup x = some (.op ps d []) ∧ Mentions y d)

/-- A name the module's scopes agree on without a further look: reserved, not defined, or a constant; or one of `C`. -/
def Tame (Δ : Env) (C : _root_.String → Prop) (y : _root_.String) : Prop :=
  y ∈ reserved ∨ Δ.lookup y = none ∨ (∃ v, Δ.lookup y = some (.val v)) ∨ C y

omit h in
theorem Kinds.ag_iff {θ : Kinds} {y : _root_.String} : θ.ag y = true ↔ y ∈ reserved ∨ y ∈ θ.clean ∨ y ∉ θ.bound := by
  simp [Kinds.ag, or_assoc]

omit h in
theorem Kinds.ag_false {θ : Kinds} {y : _root_.String} : θ.ag y = false ↔ y ∉ reserved ∧ y ∉ θ.clean ∧ y ∈ θ.bound := by
  simp [Kinds.ag, and_assoc]

/-- A name bound where `\cdot` is read beside a recursive operator is no name its operands may mention (`Kinds.ag`),
so that the environment's entry for it is not one `EnvRep.raise_unread` must keep. -/
def Kinds.Free (θ : Kinds) (x : _root_.String) : Prop := θ.cdotU = true → θ.ag x = false

/-- `z` is a definition of the module: an expression or an operator in `Δ`. -/
def IsDef (Δ : Env) (z : _root_.String) : Prop :=
  ∃ d, Δ.lookup z = some (.expr d []) ∨ ∃ ps, Δ.lookup z = some (.op ps d [])

/-- What `\cdot` beside a recursive operator asks of the module's definitions, besides `DefsRep`: that each depth has
a scope for them, that the names `ag` of the operands' mentions are ones the scopes agree on (`Tame`): reserved, not
defined, a constant, or a clean definition (`θ.clean`), that the parameters of an operator are no such names, and
that a clean definition is not hidden (`RD`) nor recursive and reads only tame names (clean ones that the rank `r` puts
lower). -/
def ModClean (M : Model U) (ι : _root_.String → U) (θ : Kinds) (Δ : Env) (OD RD : List _root_.String) : Prop :=
  (∀ N', ∃ Δ₀ : Scope U, DefsRep M ι θ Δ N' Δ₀ OD RD) ∧
  (∀ y, θ.ag y = true → Tame Δ (fun z => z ∈ θ.clean ∧ IsDef Δ z) y) ∧
  (∀ x ps d, Δ.lookup x = some (.op ps d []) → ∀ p ∈ ps, θ.Free p) ∧
  ∃ r : _root_.String → _root_.Nat, ∀ x, x ∈ θ.clean → IsDef Δ x → x ∉ reserved ∧ x ∉ RD ∧ θ.recs x = false ∧
    ∀ y, Step Δ x y → Tame Δ (fun z => z ∈ θ.clean ∧ IsDef Δ z) y ∧ (y ∈ θ.clean ∧ IsDef Δ y → r y < r x)

omit h in
/-- `ModClean` reads `Δ` only through its lookups. -/
theorem ModClean.congr {Δ₁ Δ₂ : Env} (hl : ∀ x, Δ₁.lookup x = Δ₂.lookup x) {OD RD : List _root_.String}
    (hc : ModClean M ι θ Δ₁ OD RD) : ModClean M ι θ Δ₂ OD RD := by
  simp only [ModClean, Tame, Step, IsDef, hl] at hc ⊢
  exact ⟨fun N' => (hc.1 N').imp fun _ hD => hD.congr hl, hc.2⟩

/-- Names bound as ref binds them, each to what it stands for: a value to
its element, an expression (a definition, `LET x == d`) to its meaning
where it is defined, an operator (`LET x(ps) == d`) to its body's meaning
of its arguments, a recursive function to the function, to depth `N`;
beneath them the module's definitions; `O` the names of the operators,
`R` of the recursive functions. -/
inductive EnvRep (M : Model U) (ι : _root_.String → U) (θ : Kinds) (Δ : Env) (w : World) (N : _root_.Nat) :
    List _root_.String → List _root_.String → Env → Scope U → Prop
  | nil {Δ' : Scope U} {OD RD} : DefsRep M ι θ Δ (N + θ.shift w) Δ' OD RD → (θ.cdotU = true → ModClean M ι θ Δ OD RD) →
      EnvRep M ι θ Δ w N OD RD [] Δ'
  | val {O R x v u ρ ρ'} : x ∉ reserved → x ∉ R → Rep M ι v u → EnvRep M ι θ Δ w N O R ρ ρ' →
      EnvRep M ι θ Δ w N O R ((x, .val v) :: ρ) ((x, .exp fun _ => u) :: ρ')
  | expr {O R O₀ R₀ x d ρ₀ ρ₀' ρ ρ'} : x ∉ reserved → x ∉ R → Core θ O₀ R₀ d → EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀' →
      EnvRep M ι θ Δ w N O R ρ ρ' → θ.Free x →
      EnvRep M ι θ Δ w N O R ((x, .expr d ρ₀) :: ρ) ((x, .exp (M.den ρ₀' d)) :: ρ')
  | op {O R O₀ R₀ x ps ks kf d ρ₀ ρ₀' ρ ρ'} {G : List (Arg U) → Exp U} : x ∉ reserved → ps ≠ [] →
      (∀ p ∈ ps, p ∉ reserved) → (∀ p ∈ ps, p ∉ R₀) →
      (∀ j, kindAt θ x j = true → ks.getD j false = true ∧ kf.getD j false = true) →
      (∀ p ∈ opsIn ps ks, ∀ j, kindAt θ p j = false) →
      (∀ j p, ps[j]? = some p → setAt θ x j = true → θ.sets p = true ∧ θ.recs p = false) →
      OpMeans M ι θ Δ (N + θ.shift w) ps kf d (opsIn ps ks ++ O₀) ρ₀ ρ₀' O₀ R₀ G →
      OpBody θ x (opsIn ps ks ++ O₀) R₀ d → EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀' → EnvRep M ι θ Δ w N O R ρ ρ' → θ.cdotU = false →
      EnvRep M ι θ Δ w N (x :: O) R ((x, .op ps d ρ₀) :: ρ) ((x, .op G) :: ρ')
  | setExpr {O R O₀ R₀ x d ρ₀ ρ₀' ρ ρ'} : x ∉ reserved → x ∉ R → SetE θ O₀ R₀ d → EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀' →
      EnvRep M ι θ Δ w N O R ρ ρ' → θ.Free x →
      EnvRep M ι θ Δ w N (x :: O) R ((x, .expr d ρ₀) :: ρ) ((x, .exp (M.den ρ₀' d)) :: ρ')
  | self {O R L F ρ ρ'} : EnvRep M ι θ Δ w N O R ρ ρ' →
      EnvRep M ι θ Δ w N O R (("$self", .val L) :: ρ) (("$self", .exp fun _ => F) :: ρ')
  /-- A recursive function ref keeps unevaluated. Beside `FcnRep` (its applications below depth `N`) it keeps where `L`
  and `F` come from, as `recfcn_app` has them: `L` is the function written `f[x \in S] == b` in a closure `ρc` (its
  scope `ρc'`, at the same depth `N`), state `σc` (`mc`), and `F` is a fixed point of the body's meaning there: `hF`,
  the hypothesis `recfcn_app` asks of `F`. `FcnRep.raise` needs it to move `FcnRep` to a greater depth. -/
  | fcn {O R f L F ρ₀ ρ ρ' S x b ρc ρc' σc mc} : f ∉ reserved → θ.fcns f = false → θ.flat = false →
      ρ₀.lookup "$self" = some (.val L) → L.canon = L → FcnRep M ι w N L F →
      x ∉ reserved → x ∉ R → Core θ (f :: O) (f :: R) b → StRep M ι σc mc →
      L = .lazy (.fcn S x (.letIn f [] (.name "$self") b) ρc σc) →
      (∀ k a A r, Canon a → Rep M ι a A →
        (tie Oracle.exec w k).app L a = .ok r →
        Rep M ι r (M.den ((x, .exp fun _ => A) :: ("$self", .exp fun _ => F) :: ρc') (.letIn f [] (.name "$self") b) mc) →
        Rep M ι r (M.fapply F A)) →
      EnvRep M ι θ Δ w N O R ρc ρc' →
      EnvRep M ι θ Δ w N O R ρ ρ' → θ.cdotU = false →
      EnvRep M ι θ Δ w N (f :: O) (f :: R) ((f, .expr (.name "$self") ρ₀) :: ρ) ((f, .exp fun _ => F) :: ρ')
  | recNat {O R O₀ R₀ f x γ a b ρ₀ ρ₀' ρ ρ'} : NatRecOk θ O₀ R₀ f x γ a b → EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀' →
      EnvRep M ι θ Δ w N O R ρ ρ' → θ.cdotU = false →
      EnvRep M ι θ Δ w N (f :: O) (f :: R) ((f, .expr (natRec f x γ a b) ρ₀) :: ρ)
        ((f, .exp (M.den ρ₀' (natRec f x γ a b))) :: ρ')
  | fcnLit {O R O₀ R₀ f y s e ρ₀ ρ₀' ρ ρ'} : f ∉ reserved → θ.fcns f = true → f ∉ R → FcnLit θ O₀ R₀ y s e →
      EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀' → EnvRep M ι θ Δ w N O R ρ ρ' → θ.cdotU = false →
      EnvRep M ι θ Δ w N (f :: O) (f :: R) ((f, .expr (.bind .fcn y s e) ρ₀) :: ρ)
        ((f, .exp (M.den ρ₀' (.bind .fcn y s e))) :: ρ')
  /-- A name bound to a definition the fragment does not read, of `R`: nothing of it is claimed. -/
  | hide {O R x d ρ₀ u ρ ρ'} : x ∉ reserved → x ∉ O → EnvRep M ι θ Δ w N O R ρ ρ' →
      EnvRep M ι θ Δ w N O (x :: R) ((x, .expr d ρ₀) :: ρ) ((x, .exp u) :: ρ')
  /-- A name bound to a value ref has, of `R`: nothing of it is claimed. `@` of an `EXCEPT`, bound to the value it updates, which is no
  `Rep` where that is a function kept unevaluated. -/
  | hideVal {O R x v u ρ ρ'} : x ∉ reserved → x ∉ O → EnvRep M ι θ Δ w N O R ρ ρ' →
      EnvRep M ι θ Δ w N O (x :: R) ((x, .val v) :: ρ) ((x, .exp u) :: ρ')

omit h in
/-- What a name bound to an operator, `ps` its parameters, `d` its body,
stands for: `G` is the body's meaning of arguments that fit the kinds
`kf`, those of `x`'s parameters that are operators as `θ` has them, at
least; `ks` says which of `ps` are operators in the body, as many as
`θ` says of `x`. An operator parameter's parameters are not operators. -/
def OpBound (M : Model U) (ι : _root_.String → U) (θ : Kinds) (Δ : Env)
    (w : World) (N : _root_.Nat) (x : _root_.String) (ps : List _root_.String) (d : Expr) (ρ₀ : Env)
    (G : List (Arg U) → Exp U) : Prop :=
  ∃ O₀ R₀ ks kf ρ₀', ps ≠ [] ∧ (∀ p ∈ ps, p ∉ reserved) ∧ (∀ p ∈ ps, p ∉ R₀) ∧
    (∀ j, kindAt θ x j = true → ks.getD j false = true ∧ kf.getD j false = true) ∧
    (∀ p ∈ opsIn ps ks, ∀ j, kindAt θ p j = false) ∧ (∀ j p, ps[j]? = some p → setAt θ x j = true → θ.sets p = true ∧ θ.recs p = false) ∧
    OpMeans M ι θ Δ (N + θ.shift w) ps kf d (opsIn ps ks ++ O₀) ρ₀ ρ₀' O₀ R₀ G ∧
    OpBody θ x (opsIn ps ks ++ O₀) R₀ d ∧ EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀' ∧ ∀ p ∈ ps, θ.Free p

omit h in
theorem Kinds.Free.of_off {θ : Kinds} {x : _root_.String} (h : θ.cdotU = false) : θ.Free x := fun h' => absurd h' (by simp [h])

omit h in
theorem EnvRep.nil_clean {w N O R} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R [] ρ') : θ.cdotU = true → ModClean M ι θ Δ O R := by
  cases hr with
  | nil _ hc => exact hc

omit h in
theorem EnvRep.mono {w N N' O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hN : N' ≤ N) :
    EnvRep M ι θ Δ w N' O R ρ ρ' := by
  induction hr with
  | nil hD hc => exact .nil (hD.mono (by omega)) hc
  | val hx hR r _ ih => exact .val hx hR r ih
  | expr hx hR cd _ _ hcd ih0 ih => exact .expr hx hR cd ih0 ih hcd
  | op hx hps hp hpR hks hfo hsl hG cd _ _ hcd ih0 ih => exact .op hx hps hp hpR hks hfo hsl (hG.mono (by omega)) cd ih0 ih hcd
  | setExpr hx hR cd _ _ hcd ih0 ih => exact .setExpr hx hR cd ih0 ih hcd
  | self _ ih => exact .self ih
  | fcn hf hfc hfl hL hc hF hx hxR cb hs hLe hFix _ _ hcd ihc ih => exact .fcn hf hfc hfl hL hc (hF.mono hN) hx hxR cb hs hLe hFix ihc ih hcd
  | recNat hn _ _ hcd ih0 ih => exact .recNat hn ih0 ih hcd
  | fcnLit hf hfc hR hl _ _ hcd ih0 ih => exact .fcnLit hf hfc hR hl ih0 ih hcd
  | hide hx hO _ ih => exact .hide hx hO ih
  | hideVal hx hO _ ih => exact .hideVal hx hO ih

omit h in
/-- Where no operator is recursive, an operator's meaning does not depend on the depth. -/
theorem OpMeans.raise (hrec : ∀ x, θ.recs x = false) {N N' ps ks d OB ρ₀ ρ₀' O₀ R₀} {G : List (Arg U) → Exp U}
    (hm : OpMeans M ι θ Δ N ps ks d OB ρ₀ ρ₀' O₀ R₀ G) : OpMeans M ι θ Δ N' ps ks d OB ρ₀ ρ₀' O₀ R₀ G :=
  hm.imp id fun hh => by obtain ⟨y, hy, -⟩ := hh.2.1; simp [hrec] at hy

omit h in
/-- `DefsRep` to a depth holds to a greater one, where no operator is recursive. -/
theorem DefsRep.raise (hrec : ∀ x, θ.recs x = false) {N N' : _root_.Nat} {Δ' : Scope U} {OD RD : List _root_.String}
    (hD : DefsRep M ι θ Δ N Δ' OD RD) : DefsRep M ι θ Δ N' Δ' OD RD := by
  rw [DefsRep.eq_1] at hD ⊢
  refine ⟨hD.1, hD.2.1, fun x hx => ?_⟩
  rcases hD.2.2 x hx with h0 | h0 | h0 | ⟨ps, d, G, h1, h2, hG, rest⟩ | h0 | h0 | h0 | h0
  · exact .inl h0
  · exact .inr (.inl h0)
  · exact .inr (.inr (.inl h0))
  · exact .inr (.inr (.inr (.inl ⟨ps, d, G, h1, h2, hG.imp id fun hh => absurd hh.1.1 (by simp [hrec]), rest⟩)))
  · exact .inr (.inr (.inr (.inr (.inl h0))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h0)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h0))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h0))))))

omit h in
/-- Where an environment reads its depth: a recursive operator's meaning (`DefsRep`, `OpMeans`), and a function ref keeps
unevaluated (`FcnRep`). Nothing else of `EnvRep` mentions `N`. What each of them gives at a depth `N'`, given at `N`. -/
structure Raisable (M : Model U) (ι : _root_.String → U) (θ : Kinds) (Δ : Env) (w : World) (N N' : _root_.Nat) : Prop where
  defs : ∀ {Δ' : Scope U} {OD RD : List _root_.String},
    DefsRep M ι θ Δ (N + θ.shift w) Δ' OD RD → DefsRep M ι θ Δ (N' + θ.shift w) Δ' OD RD
  op : ∀ {ps ks d OB ρ₀ ρ₀' O₀ R₀} {G : List (Arg U) → Exp U},
    OpMeans M ι θ Δ (N + θ.shift w) ps ks d OB ρ₀ ρ₀' O₀ R₀ G → OpMeans M ι θ Δ (N' + θ.shift w) ps ks d OB ρ₀ ρ₀' O₀ R₀ G
  fcn : θ.flat = false → ∀ {L F}, FcnRep M ι w N L F → FcnRep M ι w N' L F

omit h in
/-- What names stand for at a depth `N` they stand for at `N'`, where each place that reads the depth is raised
(`Raisable`). -/
theorem EnvRep.raise_of {w N N' O R} (hz : Raisable M ι θ Δ w N N') {ρ : Env} {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') : EnvRep M ι θ Δ w N' O R ρ ρ' := by
  induction hr with
  | nil hD hc => exact .nil (hz.defs hD) hc
  | val hx hR r _ ih => exact .val hx hR r ih
  | expr hx hR cd _ _ hcd ih0 ih => exact .expr hx hR cd ih0 ih hcd
  | op hx hps hp hpR hks hfo hsl hG cd _ _ hcd ih0 ih => exact .op hx hps hp hpR hks hfo hsl (hz.op hG) cd ih0 ih hcd
  | setExpr hx hR cd _ _ hcd ih0 ih => exact .setExpr hx hR cd ih0 ih hcd
  | self _ ih => exact .self ih
  | fcn hf hfc hfl hL hc hN hx hxR cb hs hLe hFix _ _ hcd ihc ih =>
    exact .fcn hf hfc hfl hL hc (hz.fcn hfl hN) hx hxR cb hs hLe hFix ihc ih hcd
  | recNat hn _ _ hcd ih0 ih => exact .recNat hn ih0 ih hcd
  | fcnLit hf hfc hR hl _ _ hcd ih0 ih => exact .fcnLit hf hfc hR hl ih0 ih hcd
  | hide hx hO _ ih => exact .hide hx hO ih
  | hideVal hx hO _ ih => exact .hideVal hx hO ih

omit h in
/-- Where the module has no recursive function or operator (`Kinds.flat`, `Kinds.enab`), what names stand for does not depend on
the depth. -/
theorem EnvRep.raise (hflat : θ.flat = true) (henab : θ.enab = true) {w N O R} {ρ : Env} {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (N' : _root_.Nat) : EnvRep M ι θ Δ w N' O R ρ ρ' :=
  hr.raise_of ⟨fun hD => hD.raise (θ.recs_enab henab), fun hm => hm.raise (θ.recs_enab henab),
    fun hfl => absurd hfl (by simp [hflat])⟩

omit h in
/-- Where ref answers `ENABLED A` or `A \cdot B` of actions of the fragment, the world answers as every model does. Ref's
answer is the search of a world with no answer of its own, at a depth of its own (`enabledAt`, `cdotBy`): not one
`eval_rep`'s induction on depth reaches, so `eval_rep` asks it of the world (`enabledOk_oracle`). -/
def EnabledOk (M : Model U) (ι : _root_.String → U) (θ : Kinds) (Δ : Env) (w : World) : Prop :=
  ((θ.enab = true ∨ θ.deep = true) → ∀ {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U},
    StRep M ι σ m → ∀ {ρ : Env} {ρ' : Scope U} {A : Expr} {v : Val}, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R A →
    (tie Oracle.exec w n).eval σ ρ (.op "ENABLED" [A]) = .ok v → Rep M ι v (M.den ρ' (.op "ENABLED" [A]) m)) ∧
  (∀ {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U},
    StRep M ι σ m → ∀ {ρ : Env} {ρ' : Scope U} {A B : Expr} {v : Val},
    (θ.enab = true ∨ θ.deep = true ∨ (θ.cdotU = true ∧ (∀ y, Mentions y A → θ.ag y = true) ∧ (∀ y, Mentions y B → θ.ag y = true))) →
    EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R A →
    Core θ O R B → (tie Oracle.exec w n).eval σ ρ (.op "\\cdot" [A, B]) = .ok v →
    Rep M ι v (M.den ρ' (.op "\\cdot" [A, B]) m))

/-- Each expression of the fragment ref evaluates at a depth below `K`
stands for its value: what a set kept unevaluated asks of its
expressions when `\in` asks of it at depths to `K`. -/
def SoundBelow (M : Model U) (ι : _root_.String → U) (θ : Kinds) (Δ : Env) (w : World) (K : _root_.Nat) : Prop :=
  ∀ j < K, ∀ N', j ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
    EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e → (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m)

omit h in
theorem SoundBelow.mono {w K K'} (hs : SoundBelow M ι θ Δ w K) (hK : K' ≤ K) : SoundBelow M ι θ Δ w K' :=
  fun j hj => hs j (by omega)

omit h in
theorem EnvRep.lookup {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {x : _root_.String}
    (hx : x ∉ reserved) :
    ((ρ.lookup x <|> Δ.lookup x) = none ∧ ρ'.lookup x = none ∧ x ∉ O) ∨
    (∃ v u, (ρ.lookup x <|> Δ.lookup x) = some (.val v) ∧ ρ'.lookup x = some (.exp fun _ => u) ∧ Rep M ι v u ∧
      x ∉ R) ∨
    (∃ O₀ R₀ d ρ₀ ρ₀', (ρ.lookup x <|> Δ.lookup x) = some (.expr d ρ₀) ∧ ρ'.lookup x = some (.exp (M.den ρ₀' d)) ∧
      Core θ O₀ R₀ d ∧ EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀' ∧ x ∉ R) ∨
    (∃ ps d ρ₀ G, (ρ.lookup x <|> Δ.lookup x) = some (.op ps d ρ₀) ∧ ρ'.lookup x = some (.op G) ∧
      OpBound M ι θ Δ w N x ps d ρ₀ G ∧ x ∈ O) ∨
    (∃ O₀ R₀ d ρ₀ ρ₀', (ρ.lookup x <|> Δ.lookup x) = some (.expr d ρ₀) ∧ ρ'.lookup x = some (.exp (M.den ρ₀' d)) ∧
      SetE θ O₀ R₀ d ∧ EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀' ∧ x ∈ O ∧ x ∉ R) ∨
    (∃ L F ρ₀, (ρ.lookup x <|> Δ.lookup x) = some (.expr (.name "$self") ρ₀) ∧ ρ₀.lookup "$self" = some (.val L) ∧
      L.canon = L ∧ ρ'.lookup x = some (.exp fun _ => F) ∧ FcnRep M ι w N L F ∧ x ∈ O ∧ x ∈ R ∧ θ.fcns x = false) ∨
    (∃ O₀ R₀ y γ a b ρ₀ ρ₀', (ρ.lookup x <|> Δ.lookup x) = some (.expr (natRec x y γ a b) ρ₀) ∧
      ρ'.lookup x = some (.exp (M.den ρ₀' (natRec x y γ a b))) ∧ NatRecOk θ O₀ R₀ x y γ a b ∧
      EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀' ∧ x ∈ O ∧ x ∈ R) ∨
    (∃ d ρ₀, ((ρ.lookup x <|> Δ.lookup x) = some (.expr d ρ₀) ∨ (∃ ps, (ρ.lookup x <|> Δ.lookup x) = some (.op ps d ρ₀)) ∨
      ∃ v, (ρ.lookup x <|> Δ.lookup x) = some (.val v)) ∧
      (x ∈ O → ∃ ps, ps ≠ [] ∧ (ρ.lookup x <|> Δ.lookup x) = some (.op ps d ρ₀)) ∧ x ∈ R) ∨
    (∃ O₀ R₀ y s e ρ₀ ρ₀', (ρ.lookup x <|> Δ.lookup x) = some (.expr (.bind .fcn y s e) ρ₀) ∧
      ρ'.lookup x = some (.exp (M.den ρ₀' (.bind .fcn y s e))) ∧ FcnLit θ O₀ R₀ y s e ∧
      EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀' ∧ θ.fcns x = true ∧ x ∈ O ∧ x ∈ R) := by
  induction hr with
  | @nil Δ' OD RD hD hc =>
    show (Δ.lookup x = none ∧ _) ∨ (∃ v u, Δ.lookup x = _ ∧ _) ∨ (∃ O₀ R₀ d ρ₀ ρ₀', Δ.lookup x = _ ∧ _) ∨
      (∃ ps d ρ₀ G, Δ.lookup x = _ ∧ _) ∨ (∃ O₀ R₀ d ρ₀ ρ₀', Δ.lookup x = _ ∧ _) ∨
      (∃ L F ρ₀, Δ.lookup x = _ ∧ _) ∨ (∃ O₀ R₀ y γ a b ρ₀ ρ₀', Δ.lookup x = _ ∧ _) ∨ (∃ d ρ₀, _ ∧ _) ∨
      (∃ O₀ R₀ y s e ρ₀ ρ₀', Δ.lookup x = _ ∧ _)
    rw [DefsRep.eq_1] at hD
    rcases hD.2.2 x hx with h0 | ⟨v, u, h1, h2, r, hR⟩ | ⟨d, h1, h2, cd, hR⟩ |
      ⟨ps, d, G, h1, h2, hG, h3, h4, hpR, hfo, hsl, h5, h6⟩ | ⟨d, h1, h2, cd, h3, hR⟩ | ⟨y, γ, a, b, h1, h2, hn, h3, hR⟩ |
      ⟨d, h1, h3, hR⟩ | ⟨y, s, e, h1, h2, hl, h3, h4, h5⟩
    · exact .inl h0
    · exact .inr (.inl ⟨v, u, h1, h2, r, hR⟩)
    · exact .inr (.inr (.inl ⟨OD, RD, d, [], Δ', h1, h2, cd, .nil (by rw [DefsRep.eq_1]; exact hD) hc, hR⟩))
    · exact .inr (.inr (.inr (.inl ⟨ps, d, [], _, h1, h2,
        ⟨OD, RD, θ x, θ x, Δ', h3, h4, hpR, fun _ h => ⟨h, h⟩, hfo, hsl, hG.imp (fun hG as _ => hG as) fun ⟨hr, i, T, H, hGH, hT, hf, hv⟩ => ⟨rfl, ⟨x, hr.1, hr.2, h1⟩, h5.finSet hr.1, i, T, H, fun a _ => hGH a, hT, hf, hv⟩, h5,
          .nil (by rw [DefsRep.eq_1]; exact hD) hc, fun p hp hcd => (hc hcd).2.2.1 x ps d h1 p hp hcd⟩, h6⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨OD, RD, d, [], Δ', h1, h2, cd, .nil (by rw [DefsRep.eq_1]; exact hD) hc, h3, hR⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨OD, RD, y, γ, a, b, [], Δ', h1, h2, hn, .nil (by rw [DefsRep.eq_1]; exact hD) hc, h3, hR⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, [], h1.elim .inl fun h => .inr (.inl h), h3, hR⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨OD, RD, y, s, e, [], Δ', h1, h2, hl, .nil (by rw [DefsRep.eq_1]; exact hD) hc, h3, h4, h5⟩)))))))
  | @val O R y v u ρ ρ' _ hR r _ ih =>
    simp only [List.lookup]
    by_cases e : x = y
    · subst e; exact .inr (.inl ⟨v, u, by simp, by simp, r, hR⟩)
    · have : (x == y) = false := by simp [e]
      simp only [this]; exact ih
  | @expr O R O₀ R₀ y d ρ₀ ρ₀' ρ ρ' _ hR cd r0 _ _ _ ih =>
    simp only [List.lookup]
    by_cases e : x = y
    · subst e; exact .inr (.inr (.inl ⟨O₀, R₀, d, ρ₀, ρ₀', by simp, by simp, cd, r0, hR⟩))
    · have : (x == y) = false := by simp [e]
      simp only [this]; exact ih
  | @op O R O₀ R₀ y ps ks kf d ρ₀ ρ₀' ρ ρ' G _ hps hp hpR hks hfo hsl hG cd r0 _ hcd _ ih =>
    simp only [List.lookup]
    by_cases e : x = y
    · subst e
      exact .inr (.inr (.inr (.inl ⟨ps, d, ρ₀, G, by simp, by simp,
        ⟨O₀, R₀, ks, kf, ρ₀', hps, hp, hpR, hks, hfo, hsl, hG, cd, r0, fun _ _ h => absurd h (by simp [hcd])⟩, .head _⟩)))
    · have : (x == y) = false := by simp [e]
      simp only [this]
      rcases ih with ⟨h1, h2, h3⟩ | ih | ih | ⟨ps', d', ρ₁, G', h1, h2, h3, h8⟩ |
        ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨L, F, ρ₁, h1, h2, h2', h3, h4, h5, h6⟩ |
        ⟨O₁, R₁, y₁, γ₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨d₁, ρ₂, j1, j2, j3⟩ |
        ⟨O₁, R₁, y₁, s₁, e₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6, h7⟩
      · exact .inl ⟨h1, h2, by simp [e, h3]⟩
      · exact .inr (.inl ih)
      · exact .inr (.inr (.inl ih))
      · exact .inr (.inr (.inr (.inl ⟨ps', d', ρ₁, G', h1, h2, h3, .tail _ h8⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, h6⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨L, F, ρ₁, h1, h2, h2', h3, h4, .tail _ h5, h6⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, y₁, γ₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, h6⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d₁, ρ₂, j1, fun hm => j2 (by simpa [e] using hm), j3⟩)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨O₁, R₁, y₁, s₁, e₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, .tail _ h6, h7⟩)))))))
  | @setExpr O R O₀ R₀ y d ρ₀ ρ₀' ρ ρ' _ hR cd r0 _ _ _ ih =>
    simp only [List.lookup]
    by_cases e : x = y
    · subst e; exact .inr (.inr (.inr (.inr (.inl ⟨O₀, R₀, d, ρ₀, ρ₀', by simp, by simp, cd, r0, .head _, hR⟩))))
    · have : (x == y) = false := by simp [e]
      simp only [this]
      rcases ih with ⟨h1, h2, h3⟩ | ih | ih | ⟨ps', d', ρ₁, G', h1, h2, h3, h8⟩ |
        ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨L, F, ρ₁, h1, h2, h2', h3, h4, h5, h6⟩ |
        ⟨O₁, R₁, y₁, γ₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨d₁, ρ₂, j1, j2, j3⟩ |
        ⟨O₁, R₁, y₁, s₁, e₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6, h7⟩
      · exact .inl ⟨h1, h2, by simp [e, h3]⟩
      · exact .inr (.inl ih)
      · exact .inr (.inr (.inl ih))
      · exact .inr (.inr (.inr (.inl ⟨ps', d', ρ₁, G', h1, h2, h3, .tail _ h8⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, h6⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨L, F, ρ₁, h1, h2, h2', h3, h4, .tail _ h5, h6⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, y₁, γ₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, h6⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d₁, ρ₂, j1, fun hm => j2 (by simpa [e] using hm), j3⟩)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨O₁, R₁, y₁, s₁, e₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, .tail _ h6, h7⟩)))))))
  | self _ ih =>
    have : (x == "$self") = false := by simp; rintro rfl; exact hx (by simp [reserved])
    simp only [List.lookup, this]; exact ih
  | @fcn O R f L F ρ₀ ρ ρ' _ _ _ _ _ _ _ _ hfc _ hL hc hF _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [List.lookup]
    by_cases e : x = f
    · subst e; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨L, F, ρ₀, by simp, hL, hc, by simp, hF, .head _, .head _, hfc⟩)))))
    · have : (x == f) = false := by simp [e]
      simp only [this]
      rcases ih with ⟨h1, h2, h3⟩ | ⟨v, u, h1, h2, h3, h4⟩ | ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5⟩ |
        ⟨ps', d', ρ₁, G', h1, h2, h3, h8⟩ |
        ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨L', F', ρ₁, h1, h2, h2', h3, h4, h5, h6⟩ |
        ⟨O₁, R₁, y₁, γ₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨d₁, ρ₂, j1, j2, j3⟩ |
        ⟨O₁, R₁, y₁, s₁, e₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6, h7⟩
      · exact .inl ⟨h1, h2, by simp [e, h3]⟩
      · exact .inr (.inl ⟨v, u, h1, h2, h3, by simp [e, h4]⟩)
      · exact .inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, by simp [e, h5]⟩))
      · exact .inr (.inr (.inr (.inl ⟨ps', d', ρ₁, G', h1, h2, h3, .tail _ h8⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, by simp [e, h6]⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨L', F', ρ₁, h1, h2, h2', h3, h4, .tail _ h5, .tail _ h6.1, h6.2⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, y₁, γ₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, .tail _ h6⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d₁, ρ₂, j1, fun hm => j2 (by simpa [e] using hm), .tail _ j3⟩)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨O₁, R₁, y₁, s₁, e₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, .tail _ h6, .tail _ h7⟩)))))))
  | @recNat O R O₀ R₀ f y γ a b ρ₀ ρ₀' ρ ρ' hn r0 _ _ _ ih =>
    simp only [List.lookup]
    by_cases e : x = f
    · subst e; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨O₀, R₀, y, γ, a, b, ρ₀, ρ₀', by simp, by simp, hn, r0, .head _, .head _⟩))))))
    · have : (x == f) = false := by simp [e]
      simp only [this]
      rcases ih with ⟨h1, h2, h3⟩ | ⟨v, u, h1, h2, h3, h4⟩ | ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5⟩ |
        ⟨ps', d', ρ₁, G', h1, h2, h3, h8⟩ |
        ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨L', F', ρ₁, h1, h2, h2', h3, h4, h5, h6⟩ |
        ⟨O₁, R₁, y₁, γ₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨d₁, ρ₂, j1, j2, j3⟩ |
        ⟨O₁, R₁, y₁, s₁, e₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6, h7⟩
      · exact .inl ⟨h1, h2, by simp [e, h3]⟩
      · exact .inr (.inl ⟨v, u, h1, h2, h3, by simp [e, h4]⟩)
      · exact .inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, by simp [e, h5]⟩))
      · exact .inr (.inr (.inr (.inl ⟨ps', d', ρ₁, G', h1, h2, h3, .tail _ h8⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, by simp [e, h6]⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨L', F', ρ₁, h1, h2, h2', h3, h4, .tail _ h5, .tail _ h6.1, h6.2⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, y₁, γ₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, .tail _ h6⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d₁, ρ₂, j1, fun hm => j2 (by simpa [e] using hm), .tail _ j3⟩)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨O₁, R₁, y₁, s₁, e₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, .tail _ h6, .tail _ h7⟩)))))))

  | @fcnLit O R O₀ R₀ f y s' e' ρ₀ ρ₀' ρ ρ' hf hfc hfR hl r0 _ _ _ ih =>
    simp only [List.lookup]
    by_cases e : x = f
    · subst e; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨O₀, R₀, y, s', e', ρ₀, ρ₀', by simp, by simp, hl, r0, hfc, .head _, .head _⟩)))))))
    · have : (x == f) = false := by simp [e]
      simp only [this]
      rcases ih with ⟨h1, h2, h3⟩ | ⟨v, u, h1, h2, h3, h4⟩ | ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5⟩ |
        ⟨ps', d', ρ₁, G', h1, h2, h3, h8⟩ |
        ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨L', F', ρ₁, h1, h2, h2', h3, h4, h5, h6⟩ |
        ⟨O₁, R₁, y₁, γ₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨d₁, ρ₂, j1, j2, j3⟩ |
        ⟨O₁, R₁, y₁, s₁, e₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6, h7⟩
      · exact .inl ⟨h1, h2, by simp [e, h3]⟩
      · exact .inr (.inl ⟨v, u, h1, h2, h3, by simp [e, h4]⟩)
      · exact .inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, by simp [e, h5]⟩))
      · exact .inr (.inr (.inr (.inl ⟨ps', d', ρ₁, G', h1, h2, h3, .tail _ h8⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, by simp [e, h6]⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨L', F', ρ₁, h1, h2, h2', h3, h4, .tail _ h5, .tail _ h6.1, h6.2⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, y₁, γ₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, .tail _ h6⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d₁, ρ₂, j1, fun hm => j2 (by simpa [e] using hm), .tail _ j3⟩)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨O₁, R₁, y₁, s₁, e₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, .tail _ h6, .tail _ h7⟩)))))))

  | @hide O R f d ρ₀ u ρ ρ' hf hfO _ ih =>
    simp only [List.lookup]
    by_cases e : x = f
    · subst e; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, ρ₀, .inl (by simp), fun hO => absurd hO hfO, .head _⟩))))))) 
    · have : (x == f) = false := by simp [e]
      simp only [this]
      rcases ih with ⟨h1, h2, h3⟩ | ⟨v, u, h1, h2, h3, h4⟩ | ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5⟩ |
        ⟨ps', d', ρ₁, G', h1, h2, h3, h8⟩ |
        ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨L', F', ρ₁, h1, h2, h2', h3, h4, h5, h6⟩ |
        ⟨O₁, R₁, y₁, γ₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨d₁, ρ₂, j1, j2, j3⟩ |
        ⟨O₁, R₁, y₁, s₁, e₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6, h7⟩
      · exact .inl ⟨h1, h2, h3⟩
      · exact .inr (.inl ⟨v, u, h1, h2, h3, by simp [e, h4]⟩)
      · exact .inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, by simp [e, h5]⟩))
      · exact .inr (.inr (.inr (.inl ⟨ps', d', ρ₁, G', h1, h2, h3, h8⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5, by simp [e, h6]⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨L', F', ρ₁, h1, h2, h2', h3, h4, h5, .tail _ h6.1, h6.2⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, y₁, γ₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, .tail _ h6⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d₁, ρ₂, j1, j2, .tail _ j3⟩)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨O₁, R₁, y₁, s₁, e₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6, .tail _ h7⟩)))))))
  | @hideVal O R f v₀ u ρ ρ' hf hfO _ ih =>
    simp only [List.lookup]
    by_cases e : x = f
    · subst e; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.int 0, [], .inr (.inr ⟨v₀, by simp⟩), fun hO => absurd hO hfO, .head _⟩))))))) 
    · have : (x == f) = false := by simp [e]
      simp only [this]
      rcases ih with ⟨h1, h2, h3⟩ | ⟨v, u, h1, h2, h3, h4⟩ | ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5⟩ |
        ⟨ps', d', ρ₁, G', h1, h2, h3, h8⟩ |
        ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨L', F', ρ₁, h1, h2, h2', h3, h4, h5, h6⟩ |
        ⟨O₁, R₁, y₁, γ₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨d₁, ρ₂, j1, j2, j3⟩ |
        ⟨O₁, R₁, y₁, s₁, e₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6, h7⟩
      · exact .inl ⟨h1, h2, h3⟩
      · exact .inr (.inl ⟨v, u, h1, h2, h3, by simp [e, h4]⟩)
      · exact .inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, by simp [e, h5]⟩))
      · exact .inr (.inr (.inr (.inl ⟨ps', d', ρ₁, G', h1, h2, h3, h8⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5, by simp [e, h6]⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨L', F', ρ₁, h1, h2, h2', h3, h4, h5, .tail _ h6.1, h6.2⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, y₁, γ₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, .tail _ h6⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d₁, ρ₂, j1, j2, .tail _ j3⟩)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨O₁, R₁, y₁, s₁, e₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6, .tail _ h7⟩)))))))

omit h in

theorem EnvRep.lookup_prelude {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    {o : _root_.String} (ho : o ∈ reserved) (hs : o ≠ "$self") :
    (ρ.lookup o <|> Δ.lookup o) = none ∧ ρ'.lookup o = M.preludeScope.lookup o := by
  induction hr with
  | nil hD => rw [DefsRep.eq_1] at hD; exact hD.1 o ho
  | @val _ _ y v u ρ ρ' hy _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih
  | @expr _ _ _ _ y d ρ₀ ρ₀' ρ ρ' hy _ _ _ _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih
  | @op _ _ _ _ y _ _ _ _ _ _ _ _ _ hy _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih
  | @setExpr _ _ _ _ y _ _ _ _ _ hy _ _ _ _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih
  | self _ ih =>
    have : (o == "$self") = false := by simpa using hs
    simp only [List.lookup, this]; exact ih
  | @fcn _ _ y _ _ _ _ _ _ _ _ _ _ _ _ hy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih
  | @recNat _ _ _ _ y _ _ _ _ _ _ _ _ hn _ _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hn.hf ho
    simp only [List.lookup, this]; exact ih
  | @fcnLit _ _ _ _ y _ _ _ _ _ _ _ hy _ _ _ _ _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih
  | @hide _ _ y _ _ _ _ _ hy _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih
  | @hideVal _ _ y _ _ _ _ hy _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih

omit h in
theorem EnvRep.lookup_op {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {o : _root_.String}
    (ho : o ∈ reserved) (hp : o ∉ prelude.map (·.1)) (hs : o ≠ "$self") :
    (ρ.lookup o <|> Δ.lookup o) = none ∧ ρ'.lookup o = none := by
  rw [← preludeScope_none hp]; exact hr.lookup_prelude ho hs

omit h in
theorem core_ne_self {o : _root_.String} (ho : o ∈ coreOps) : o ≠ "$self" := by
  rintro rfl; revert ho; decide

omit h in
theorem EnvRep.lookup_core {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {o : _root_.String}
    (ho : o ∈ coreOps) : (ρ.lookup o <|> Δ.lookup o) = none ∧ ρ'.lookup o = none :=
  hr.lookup_op (reserved_of_core ho) (core_not_prelude o ho) (core_ne_self ho)

omit h in
/-- `$any` is neither a definition's name nor a variable's: the evaluator reads an unbounded quantifier. -/
theorem EnvRep.anyFree {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hw : w.defs = Δ)
    (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars) (n : _root_.Nat) :
    (((tie Oracle.exec w n).lookup ρ "$any").isNone && !(tie Oracle.exec w n).w.vars.contains "$any") = true := by
  have h1 := (hr.lookup_prelude (o := "$any") (by simp [reserved]) (by decide)).1
  have h2 := hv "$any" (by simp)
  have hw' : (tie Oracle.exec w n).w = w := by cases n <;> rfl
  simp only [Ctx.lookup, hw', hw, h1, Option.isNone_none, Bool.true_and, Bool.not_eq_true']
  simpa using h2

omit h in
/-- So `$any` is no name an expression has a value of. -/
theorem EnvRep.any_not_ok {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hw : w.defs = Δ)
    (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars) (n : _root_.Nat) (σ : St) (v : Val) :
    (tie Oracle.exec w n).ev σ ρ (.name "$any") ≠ .ok v := by
  intro he
  cases n with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at he
  | succ k =>
    have hg := hr.anyFree hw hv k
    have hg' : (((tie Oracle.exec w k).lookup ρ "$any").isNone && !(tie Oracle.exec w k).w.vars.contains "$any") = true := hg
    change Val.canon <$> (tie Oracle.exec w k).eval σ ρ (.name "$any") = .ok v at he
    cases hc : (tie Oracle.exec w k).eval σ ρ (.name "$any") with
    | error => rw [hc] at he; cases he
    | ok v' =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hg'
      have hv' : "$any" ∉ (tie Oracle.exec w k).w.vars := by simpa using hg'.2
      have hv2 := hv "$any" (by simp)
      simp [Ctx.eval, hg'.1, hv', hv2, Ctx.constant, unknown, throw, throwThe, MonadExceptOf.throw] at hc

omit h in
theorem EnvRep.ops {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') : ∀ x ∈ O, x ∉ reserved := by
  induction hr with
  | nil hD => rw [DefsRep.eq_1] at hD; exact hD.2.1
  | val _ _ _ _ ih => exact ih
  | expr _ _ _ _ _ _ _ ih => exact ih
  | op hx _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact ih y hy
  | setExpr hx _ _ _ _ _ _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact ih y hy
  | self _ ih => exact ih
  | fcn hx _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact ih y hy
  | recNat hn _ _ _ _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hn.hf
    · exact ih y hy
  | fcnLit hf _ _ _ _ _ _ _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hf
    · exact ih y hy
  | hide _ _ _ ih => exact ih
  | hideVal _ _ _ ih => exact ih

omit h in
/-- A name of a definition ref keeps unevaluated (`θ.fcns`) is bound to the function `FcnLit` asks of, or to an
operator, which ref finds no value of. -/
theorem EnvRep.fcn_def {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {f : _root_.String}
    (hO : f ∈ O) (hR : f ∈ R) (hc : θ.fcns f = true) :
    (∃ ps d ρ₀, ps ≠ [] ∧ (ρ.lookup f <|> Δ.lookup f) = some (.op ps d ρ₀)) ∨
    ∃ O₀ R₀ y s e ρ₀ ρ₀', (ρ.lookup f <|> Δ.lookup f) = some (.expr (.bind .fcn y s e) ρ₀) ∧
      ρ'.lookup f = some (.exp (M.den ρ₀' (.bind .fcn y s e))) ∧ FcnLit θ O₀ R₀ y s e ∧
      EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀' := by
  rcases hr.lookup (hr.ops f hO) with ⟨-, -, hn⟩ | ⟨_, _, -, -, -, hR'⟩ | ⟨_, _, _, _, _, -, -, -, -, hR'⟩ |
    ⟨ps, d, ρ₀, _, h1, -, ⟨_, _, _, _, _, hps, -⟩, -⟩ | ⟨_, _, _, _, _, -, -, -, -, -, hR'⟩ |
    ⟨_, _, _, -, -, -, -, -, hc'⟩ | ⟨_, _, _, _, _, _, _, _, -, -, hc', -⟩ | ⟨_, _, hJ, hJ', -⟩ |
    ⟨O₀, R₀, y, s, e, ρ₀, ρ₀', h1, h2, hl, r0, -, -⟩
  · exact absurd hO hn
  · exact absurd hR hR'
  · exact absurd hR hR'
  · exact .inl ⟨ps, d, ρ₀, hps, h1⟩
  · exact absurd hR hR'
  · rw [hc'.2.2] at hc; cases hc
  · rw [hc'.hfc] at hc; cases hc
  · obtain ⟨ps, hps, h1⟩ := hJ' hO
    exact .inl ⟨ps, _, _, hps, h1⟩
  · exact .inr ⟨O₀, R₀, y, s, e, ρ₀, ρ₀', h1, h2, hl, r0⟩

omit h in
theorem denFields_eq (ρ' : Scope U) : ∀ fs : List (_root_.String × Expr), M.denFields ρ' fs = fs.map (M.den ρ' ·.2)
  | [] => by rw [denFields]; rfl
  | _ :: fs => by rw [denFields, denFields_eq ρ' fs]; rfl

omit h in
theorem denArms_eq (ρ' : Scope U) : ∀ arms : List (Expr × Expr),
    M.denArms ρ' arms = arms.map fun a => (M.den ρ' a.1, M.den ρ' a.2)
  | [] => by rw [denArms]; rfl
  | _ :: arms => by rw [denArms, denArms_eq ρ' arms]; rfl

omit h in
theorem denUpdates_eq (ρ' : Scope U) : ∀ us : List (List Expr × Expr), M.denUpdates ρ' us =
    us.map fun q => (q.1.map (M.den ρ'), fun old => M.den (("@", .exp fun _ => old) :: ρ') q.2)
  | [] => by rw [denUpdates]; rfl
  | _ :: us => by rw [denUpdates, denUpdates_eq ρ' us, denList_eq]; rfl

omit h in
/-- `den` reads of its scope only the names `e` mentions. -/
theorem den_agree : ∀ (e : Expr) {ρ ρ' : Scope U}, Agree ρ ρ' e → M.den ρ e = M.den ρ' e
  | .bool _, _, _, _ | .int _, _, _, _ | .str _, _, _, _ => rfl
  | .lambda .., _, _, _ => by rw [den, den]
  | .name x, _, _, a => by rw [den, den, a _ .name]
  | .op o args, _, _, a =>
    den_op_congr_lam (a o .op) (fun g hg => a g (.arg hg .name))
      (fun e he => have := List.sizeOf_lt_of_mem he; den_agree e fun x hx => a x (.arg he hx))
      fun ps b hm _ =>
        have : sizeOf b < sizeOf (Expr.lambda ps b) := by simp; omega
        have := List.sizeOf_lt_of_mem hm
        den_agree b ((show Agree _ _ b from fun x hx => a x (.arg hm (.lamBody hx))).append _)
  | .bind b y s body, ρ, ρ', a => by
    have hS := den_agree s fun x hx => a x (.bindSet hx)
    have hB : ∀ (u : U), M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
      fun u => den_agree body (Agree.unders [(y, _)] fun x hx hn => a x (.bindBody (by simpa using hn) hx))
    have hR : ∀ (F u : U), M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ) body =
        M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ') body := fun F u =>
      den_agree body (Agree.unders [(y, _), ("$self", _)] fun x hx hn => a x (.bindBody (by simp at hn; exact hn.1) hx))
    cases b
    case select => rw [den, den]; simp only [hS, hB, a _ (.select rfl)]
    all_goals
      by_cases hs : s = .name "$any"
      · subst hs
        conv => lhs; rw [den]
        conv => rhs; rw [den]
        simp only [hB, hS, hR]
      · rw [den, den] <;> first | exact hs | simp only [hS, hB, hR]
  | .record fs, ρ, ρ', a => by
    have hF : fs.map (M.den ρ ·.2) = fs.map (M.den ρ' ·.2) := List.map_congr_left fun (fe : _root_.String × Expr) hfe =>
      have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
      have := List.sizeOf_lt_of_mem hfe
      den_agree fe.2 fun x hx => a x (.field hfe hx)
    rw [den, den, denFields_eq, denFields_eq, hF]
  | .recordSet fs, ρ, ρ', a => by
    have hF : fs.map (M.den ρ ·.2) = fs.map (M.den ρ' ·.2) := List.map_congr_left fun (fe : _root_.String × Expr) hfe =>
      have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
      have := List.sizeOf_lt_of_mem hfe
      den_agree fe.2 fun x hx => a x (.fieldSet hfe hx)
    rw [den, den, denFields_eq, denFields_eq, hF]
  | .except f us, _, _, a => by
    rw [den, den, denUpdates_eq, denUpdates_eq, den_agree f fun x hx => a x (.exceptFcn hx)]
    congr 1; funext m; congr 1
    refine List.map_congr_left fun q hq => ?_
    have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
    have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
    have h3 := List.sizeOf_lt_of_mem hq
    rw [List.map_congr_left fun k hk => have h4 := List.sizeOf_lt_of_mem hk
      den_agree k fun x hx => a x (.exceptKey hq hk hx)]
    congr 1; funext old
    rw [den_agree q.2 ((show Agree _ _ q.2 from fun x hx => a x (.exceptVal hq hx)).cons _ _)]
  | .letIn y ps d body, ρ, ρ', a => by
    have hB : ∀ m : Meaning U, M.den ((y, m) :: ρ) body = M.den ((y, m) :: ρ') body := fun m =>
      den_agree body (Agree.unders [(y, _)] fun x hx hn => a x (.letBody (by simpa using hn) hx))
    have hD : ∀ l : Scope U, M.den (l ++ ρ) d = M.den (l ++ ρ') d := fun l =>
      den_agree d ((show Agree _ _ d from fun x hx => a x (.letDef hx)).append l)
    have hD0 := hD []
    simp only [List.nil_append] at hD0
    rw [den, den]; simp only [hB, hD, hD0]
  | .case arms other, ρ, ρ', a => by
    have hA := List.map_congr_left (l := arms) (f := fun q => (M.den ρ q.1, M.den ρ q.2))
      (g := fun q => (M.den ρ' q.1, M.den ρ' q.2)) fun q hq => by
        have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
        have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
        have := List.sizeOf_lt_of_mem hq
        rw [den_agree q.1 fun x hx => a x (.guard hq hx), den_agree q.2 fun x hx => a x (.arm hq hx)]
    cases other with
    | none => rw [den, den, denArms_eq, denArms_eq, hA]
    | some o => rw [den, den, denArms_eq, denArms_eq, hA, den_agree o fun x hx => a x (.other hx)]
termination_by e => sizeOf e
decreasing_by all_goals first | (simp_wf; omega) | (decreasing_tactic <;> omega)

omit h in
theorem Core.not_lambda {O R : List _root_.String} {e : Expr} (ce : Core θ O R e) (ps : List _root_.String) (b : Expr) :
    e ≠ .lambda ps b := by
  cases ce <;> nofun

omit h in
theorem FcnE.not_lambda {O R : List _root_.String} {e : Expr} (cf : FcnE θ O R e) (ps : List _root_.String) (b : Expr) :
    e ≠ .lambda ps b := by
  cases cf with
  | core ce => exact ce.not_lambda ps b
  | _ => nofun

omit h in
theorem PartE.not_lambda {O R : List _root_.String} {e : Expr} (cp : PartE θ O R e) (ps : List _root_.String) (b : Expr) :
    e ≠ .lambda ps b := by
  cases cp <;> nofun

omit h in
theorem PartL.not_lambda {O R : List _root_.String} {e : Expr} (cp : PartL θ O R e) (ps : List _root_.String) (b : Expr) :
    e ≠ .lambda ps b := by
  cases cp with
  | part cp => exact cp.not_lambda ps b
  | fcn => nofun

omit h in
theorem PartSetE.not_lambda {O R : List _root_.String} {e : Expr} (cs : PartSetE θ O R e) (ps : List _root_.String) (b : Expr) :
    e ≠ .lambda ps b := by
  cases cs <;> nofun

omit h in
theorem PartFunE.not_lambda {O R : List _root_.String} {e : Expr} (cs : PartFunE θ O R e) (ps : List _root_.String) (b : Expr) :
    e ≠ .lambda ps b := by
  cases cs <;> nofun

omit h in
theorem PartMemE.not_lambda {O R : List _root_.String} {e : Expr} (cs : PartMemE θ O R e) (ps : List _root_.String) (b : Expr) :
    e ≠ .lambda ps b := by
  cases cs with
  | sets cs => exact cs.not_lambda ps b
  | «fun» cs => exact cs.not_lambda ps b
  | _ => nofun

omit h in
theorem SetsE.not_lambda {O R : List _root_.String} {e : Expr} (cs : SetsE θ O R e) (ps : List _root_.String) (b : Expr) :
    e ≠ .lambda ps b := by
  cases cs <;> nofun

omit h in
theorem SetE.not_lambda {O R : List _root_.String} {e : Expr} (cs : SetE θ O R e) (ps : List _root_.String) (b : Expr) :
    e ≠ .lambda ps b := by
  cases cs with
  | core ce => exact ce.not_lambda ps b
  | _ => nofun

omit h in
theorem Core.not_any {O R} {e : Expr} : Core θ O R e → (e matches .name "$any") = false := fun c => by
  cases c with
  | @name _ _ x _ hx _ =>
    by_cases e : x = "$any"
    · subst e; exact absurd (of_decide_eq_true rfl) hx
    · simp [e]
  | _ => rfl

omit h in
theorem SetE.not_any {O R} {e : Expr} : SetE θ O R e → (e matches .name "$any") = false := fun c => by
  cases c with
  | core c => exact c.not_any
  | @name _ _ x _ hx _ =>
    by_cases e : x = "$any"
    · subst e; exact absurd (of_decide_eq_true rfl) hx
    · simp [e]
  | _ => rfl

omit h in
theorem Core.natIf {O R} {x : _root_.String} {γ : NatGuard} {a b : Expr} (c : Core θ O R (natIf x γ a b))
    (hO : "IF" ∉ O) : Core θ O R a ∧ Core θ O R b := by
  unfold Model.natIf at c
  generalize he : Expr.op "IF" [γ.expr x, a, b] = e at c
  cases c with
  | op _ hargs => cases he; exact ⟨hargs a (by simp), hargs b (by simp)⟩
  | call ho _ => cases he; exact absurd ho hO
  | pre ho _ => cases he; simp [preOps] at ho
  | _ => simp_all

omit h in
theorem ne_of_reserved {y z : _root_.String} (hy : y ∉ reserved) (hz : z ∈ reserved) : y ≠ z := by
  rintro rfl; exact hy hz

/-- Scopes alike but at `f`, a function in each, and at `$self`; where
`k` is not `0`, the two functions alike at `x - j`, `1 <= j <= k`. -/
structure PredAgree (M : Model U) (k : _root_.Nat) (f x : _root_.String) (ρ ρ' : Scope U) : Prop where
  hf : f ∉ reserved
  hx : x ∉ reserved
  other : ∀ y, y ≠ f → y ≠ "$self" → ρ.lookup y = ρ'.lookup y
  app : ρ.lookup "app" = none
  sub : ρ.lookup "-" = none
  fcn : ∃ F F' : U, ρ.lookup f = some (.exp fun _ => F) ∧ ρ'.lookup f = some (.exp fun _ => F') ∧
    (1 ≤ k → x ≠ f ∧ ∃ u, ρ.lookup x = some (.exp fun _ => u) ∧
      ∀ j : _root_.Nat, 1 ≤ j → j ≤ k →
        M.fapply F (M.subint u (M.ofInt (j : _root_.Int))) = M.fapply F' (M.subint u (M.ofInt (j : _root_.Int))))

omit h in
theorem PredAgree.cons {k f x} {ρ ρ' : Scope U} (a : PredAgree M k f x ρ ρ') {y : _root_.String} (m : Meaning U)
    (h1 : y ≠ f) (h2 : y ≠ x) (h3 : y ≠ "app") (h4 : y ≠ "-") : PredAgree M k f x ((y, m) :: ρ) ((y, m) :: ρ') := by
  obtain ⟨hf, hx, ho, ha, hm, F, F', l1, l2, hk⟩ := a
  have ne : ∀ z, z ≠ y → ∀ (r : Scope U), ((y, m) :: r).lookup z = r.lookup z := fun z hz r => by
    have : (z == y) = false := by simp only [beq_eq_false_iff_ne]; exact hz
    simp only [List.lookup, this]
  refine ⟨hf, hx, fun z hz hs => ?_, by rw [ne _ (Ne.symm h3)]; exact ha, by rw [ne _ (Ne.symm h4)]; exact hm,
    F, F', by rw [ne _ (Ne.symm h1)]; exact l1, by rw [ne _ (Ne.symm h1)]; exact l2, fun hk' => ?_⟩
  · by_cases e : z = y
    · subst e; simp only [List.lookup, beq_self_eq_true]
    · rw [ne _ e, ne _ e]; exact ho z hz hs
  · obtain ⟨hxf, u, lu, hu⟩ := hk hk'; exact ⟨hxf, u, by rw [ne _ (Ne.symm h2)]; exact lu, hu⟩

omit h in
theorem PredAgree.appendZip {k f x} {ρ ρ' : Scope U} (a : PredAgree M k f x ρ ρ') (ps : List _root_.String)
    (l : List (Meaning U)) (hps : ∀ p ∈ ps, p ∉ reserved) (h1 : f ∉ ps) (h2 : x ∉ ps) :
    PredAgree M k f x (ps.zip l ++ ρ) (ps.zip l ++ ρ') := by
  obtain ⟨hf, hx, ho, ha, hm, F, F', l1, l2, hk⟩ := a
  have ne : ∀ z, z ∉ ps → ∀ (r : Scope U), (ps.zip l ++ r).lookup z = r.lookup z := fun z hz r => by
    rw [List.lookup_append, lookup_zip_none hz]; rfl
  have nr : ∀ z ∈ reserved, z ∉ ps := fun z hz hp => hps z hp hz
  refine ⟨hf, hx, fun z hz hs => ?_, by rw [ne _ (nr _ (reserved_of_core (by simp [coreOps])))]; exact ha,
    by rw [ne _ (nr _ (reserved_of_core (by simp [coreOps])))]; exact hm,
    F, F', by rw [ne _ h1]; exact l1, by rw [ne _ h1]; exact l2, fun hk' => ?_⟩
  · rw [List.lookup_append, List.lookup_append, ho z hz hs]
  · obtain ⟨hxf, u, lu, hu⟩ := hk hk'; exact ⟨hxf, u, by rw [ne _ h2]; exact lu, hu⟩

omit h in
theorem PredAgree.append {k f x} {ρ ρ' : Scope U} (a : PredAgree M k f x ρ ρ') (ps : List _root_.String)
    (as : List (Arg U)) (hps : ∀ p ∈ ps, p ∉ reserved) (h1 : f ∉ ps) (h2 : x ∉ ps) :
    PredAgree M k f x (M.bindParams ps as ++ ρ) (M.bindParams ps as ++ ρ') :=
  a.appendZip ps _ hps h1 h2

omit h in
theorem den_pred_app {k f x} {j : _root_.Nat} {ρ ρ' : Scope U} (a : PredAgree M k f x ρ ρ') (hj : 1 ≤ j) (hjk : j ≤ k) :
    M.den ρ (.op "app" [.name f, .op "-" [.name x, .int (j : _root_.Int)]]) =
      M.den ρ' (.op "app" [.name f, .op "-" [.name x, .int (j : _root_.Int)]]) := by
  obtain ⟨hf, hx, ho, ha, hm, F, F', l1, l2, hk⟩ := a
  obtain ⟨hxf, u, lu, hu⟩ := hk (Nat.le_trans hj hjk)
  have ha' : ρ'.lookup "app" = none := by
    rw [← ho _ (ne_of_reserved hf (reserved_of_core (by simp [coreOps]))).symm (by decide)]; exact ha
  have hm' : ρ'.lookup "-" = none := by
    rw [← ho _ (ne_of_reserved hf (reserved_of_core (by simp [coreOps]))).symm (by decide)]; exact hm
  have lu' : ρ'.lookup x = some (.exp fun _ => u) := by
    rw [← ho _ hxf (ne_of_reserved hx (by simp [reserved]))]; exact lu
  funext m
  rw [den, den, ha, ha']
  simp only [denList_eq, List.map]
  rw [den, den, den, den, l1, l2, hm, hm']
  simp only [denList_eq, List.map]
  have d1 : M.den ρ (.name x) = fun _ => u := by rw [den, lu]
  have d2 : M.den ρ' (.name x) = fun _ => u := by rw [den, lu']
  rw [d1, d2]
  exact hu j hj hjk

omit h in
theorem den_pred_op {k f x} {ρ ρ' : Scope U} {o : _root_.String} {args : List Expr} (a : PredAgree M k f x ρ ρ')
    (hp : PredOnly f x k (.op o args))
    (hd : (∀ e ∈ args, PredOnly f x k e) → ∀ e ∈ args, M.den ρ e = M.den ρ' e)
    (hn : ∀ e ∈ args, ∀ ps b, e ≠ .lambda ps b) : M.den ρ (.op o args) = M.den ρ' (.op o args) := by
  cases hp with
  | pred hj hjk => exact den_pred_app a hj hjk
  | op ho hs hargs =>
    refine den_op_congr' (a.other o ho hs) (fun g hg => ?_) (hd hargs) hn
    cases hargs _ hg with | name h1 h2 => exact a.other g h1 h2

omit h in
theorem den_pred_op1 {k f x} {ρ ρ' : Scope U} {o : _root_.String} {e : Expr} (a : PredAgree M k f x ρ ρ')
    (hp : PredOnly f x k (.op o [e])) (hd : PredOnly f x k e → M.den ρ e = M.den ρ' e)
    (hn : ∀ ps b, e ≠ .lambda ps b) : M.den ρ (.op o [e]) = M.den ρ' (.op o [e]) :=
  den_pred_op a hp (fun hps e' he => by
    simp only [List.mem_singleton] at he; subst he; exact hd (hps _ (.head _)))
    fun e' he => by simp only [List.mem_singleton] at he; subst he; exact hn

omit h in
theorem den_pred_op3 {k f x} {ρ ρ' : Scope U} {o : _root_.String} {e₁ e₂ e₃ : Expr} (a : PredAgree M k f x ρ ρ')
    (hp : PredOnly f x k (.op o [e₁, e₂, e₃])) (hd₁ : PredOnly f x k e₁ → M.den ρ e₁ = M.den ρ' e₁)
    (hd₂ : PredOnly f x k e₂ → M.den ρ e₂ = M.den ρ' e₂) (hd₃ : PredOnly f x k e₃ → M.den ρ e₃ = M.den ρ' e₃)
    (hn₁ : ∀ ps b, e₁ ≠ .lambda ps b) (hn₂ : ∀ ps b, e₂ ≠ .lambda ps b) (hn₃ : ∀ ps b, e₃ ≠ .lambda ps b) :
    M.den ρ (.op o [e₁, e₂, e₃]) = M.den ρ' (.op o [e₁, e₂, e₃]) :=
  den_pred_op a hp (fun hps e' he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hd₁ (hps _ (by simp))
      · exact hd₂ (hps _ (by simp))
      · exact hd₃ (hps _ (by simp)))
    fun e' he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hn₁
      · exact hn₂
      · exact hn₃

omit h in
theorem den_pred_op2 {k f x} {ρ ρ' : Scope U} {o : _root_.String} {e₁ e₂ : Expr} (a : PredAgree M k f x ρ ρ')
    (hp : PredOnly f x k (.op o [e₁, e₂])) (hd₁ : PredOnly f x k e₁ → M.den ρ e₁ = M.den ρ' e₁)
    (hd₂ : PredOnly f x k e₂ → M.den ρ e₂ = M.den ρ' e₂)
    (hn₁ : ∀ ps b, e₁ ≠ .lambda ps b) (hn₂ : ∀ ps b, e₂ ≠ .lambda ps b) :
    M.den ρ (.op o [e₁, e₂]) = M.den ρ' (.op o [e₁, e₂]) :=
  den_pred_op a hp (fun hps e' he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hd₁ (hps _ (.head _))
      · exact hd₂ (hps _ (.tail _ (.head _))))
    fun e' he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hn₁
      · exact hn₂

omit h in
/-- `[g EXCEPT ![kk] = cc]` means the same where its parts do. -/
theorem den_except1 {ρ ρ' : Scope U} {g kk cc : Expr} (hg : M.den ρ g = M.den ρ' g) (hk : M.den ρ kk = M.den ρ' kk)
    (hc : ∀ u, M.den (("@", .exp fun _ => u) :: ρ) cc = M.den (("@", .exp fun _ => u) :: ρ') cc) :
    M.den ρ (.except g [([kk], cc)]) = M.den ρ' (.except g [([kk], cc)]) := by
  rw [den, den, denUpdates_eq, denUpdates_eq, hg]
  simp only [List.map_cons, List.map_nil, hk, hc]

omit h in
mutual
/-- Where `f` is applied only at `x - 1`, its meaning reads of `f` only
its value there. -/
theorem den_pred {O R : List _root_.String} {e : Expr} (ce : Core θ O R e) {k f x} (hp : PredOnly f x k e)
    {ρ ρ' : Scope U} (a : PredAgree M k f x ρ ρ') : M.den ρ e = M.den ρ' e := by
  have nr : ∀ {y}, y ∉ reserved → y ≠ "app" ∧ y ≠ "-" := fun hy =>
    ⟨ne_of_reserved hy (reserved_of_core (by simp [coreOps])), ne_of_reserved hy (reserved_of_core (by simp [coreOps]))⟩
  match ce with
  | .bool _ | .int _ | .str _ => rfl
  | .name .. => cases hp with | name h1 h2 => rw [den, den, a.other _ h1 h2]
  | .op _ hargs | .pre _ hargs =>
    exact den_pred_op a hp (fun hps e he => den_pred (hargs e he) (hps e he) a) fun e he => (hargs e he).not_lambda
  | @Core.call _ O _ o args _ hargs hsets hnames hlam1 hlam2 hk _ _ _ =>
    cases hp with
    | pred hj hjk => exact den_pred_app a hj hjk
    | op ho hs hpa =>
      refine den_op_congr_lam (a.other o ho hs)
        (fun g hg => by cases hpa _ hg with | name h1 h2 => exact a.other g h1 h2) (fun e he => ?_)
        (fun qs b hm es => ?_)
      · cases hla : opArgLike O e
        · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he
          cases hkj : kindAt θ o j
          · exact den_pred (hargs j e hj hla hkj) (hpa e he) a
          · exact den_pred_set (hsets j e hj hla hkj) (hpa e he) a
        · cases e with
          | lambda => simp only [den]
          | name g => cases hpa _ he with | name h1 h2 => rw [den, den, a.other g h1 h2]
          | _ => simp [opArgLike] at hla
      · cases hpa _ hm with
        | lambda hfq hxq hb =>
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
          have hq := (hk j _ hj rfl).2.2
          have ha := a.append qs (es.map .exp) (fun q hq' => (hq q hq').1) hfq hxq
          cases hs : setAt θ o j
          · exact den_pred (hlam1 j qs b hj hs) hb ha
          · exact den_pred_set (hlam2 j qs b hj hs) hb ha
  | .prime ce | .unchanged ce => exact den_pred_op1 a hp (fun h' => den_pred ce h' a) ce.not_lambda
  | .enabled _ ce => exact den_pred_op1 a hp (fun h' => den_pred ce h' a) ce.not_lambda
  | .boxAct ca cv | .angleAct ca cv =>
    exact den_pred_op2 a hp (fun h' => den_pred ca h' a) (fun h' => den_pred cv h' a) ca.not_lambda cv.not_lambda
  | .cdot _ ca cb | .cdotU _ _ _ ca cb =>
    exact den_pred_op2 a hp (fun h' => den_pred ca h' a) (fun h' => den_pred cb h' a) ca.not_lambda cb.not_lambda
  | .boxSet ca _ | .angleSet ca _ =>
    exact den_pred_op2 a hp (fun h' => den_pred ca h' a)
      (fun h' => by cases h' with | name h1 h2 => rw [den, den, a.other _ h1 h2]) ca.not_lambda (by simp)
  | .memSet _ ca cs =>
    exact den_pred_op2 a hp (fun h' => den_pred ca h' a) (fun h' => den_pred_set cs h' a) ca.not_lambda cs.not_lambda
  | .preSet _ cs => exact den_pred_op1 a hp (fun h' => den_pred_set cs h' a) cs.not_lambda
  | .subSet ca cs | .eqSet _ ca cs =>
    exact den_pred_op2 a hp (fun h' => den_pred_set ca h' a) (fun h' => den_pred_set cs h' a) ca.not_lambda cs.not_lambda
  | .appSelf _ _ _ ca =>
    exact den_pred_op2 a hp (fun h' => by cases h' with | name h1 h2 => rw [den, den, a.other _ h1 h2])
      (fun h' => den_pred ca h' a) nofun ca.not_lambda
  | .appFcn cf ca =>
    exact den_pred_op2 a hp (fun h' => den_pred_fcn cf h' a) (fun h' => den_pred ca h' a) cf.not_lambda ca.not_lambda
  | .eqFcn _ cf cg =>
    exact den_pred_op2 a hp (fun h' => den_pred_fcn cf h' a) (fun h' => den_pred_fcn cg h' a) cf.not_lambda cg.not_lambda
  | .eqPart _ cp cq =>
    exact den_pred_op2 a hp (fun h' => den_pred_partL cp h' a) (fun h' => den_pred_partL cq h' a) cp.not_lambda cq.not_lambda
  | .memPart _ cp cs =>
    exact den_pred_op2 a hp (fun h' => den_pred_part cp h' a) (fun h' => den_pred_partMem cs h' a) cp.not_lambda cs.not_lambda
  | .eqSets _ ca cb =>
    exact den_pred_op2 a hp (fun h' => den_pred_sets ca h' a) (fun h' => den_pred_sets cb h' a) ca.not_lambda cb.not_lambda
  | @Core.appMap _ _ _ y s body _ hy _ cs cb _ ca =>
    exact den_pred_op2 a hp (fun h' => by
        cases h' with
        | bind h1 h2 hs hb =>
          have hS := den_pred_set cs hs a
          have hB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
            fun u => den_pred cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
          rw [den, den]; simp only [hS, hB])
      (fun h' => den_pred ca h' a) nofun ca.not_lambda
  | @Core.bind _ _ _ b y s body hr1 _ hy _ cs cb =>
    cases hp with
    | recfcn => exact absurd rfl hr1
    | bind h1 h2 hs hb =>
      have hS := den_pred cs hs a
      have hB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
        fun u => den_pred cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
      have hany : s ≠ .name "$any" := by rintro rfl; cases cs with | name _ h _ => exact h (by simp)
      cases b <;> first | contradiction | (rw [den, den] <;> first | exact hany | simp only [hS, hB])
  | @Core.select _ _ _ y s body hy _ cs cb =>
    cases hp with
    | bind h1 h2 hs hb =>
      have hS := den_pred cs hs a
      have hB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
        fun u => den_pred cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
      rw [den, den]
      simp only [hS, hB, a.other "SelectSeq" (ne_of_reserved a.hf (by simp [reserved, prelude])).symm (by decide)]
  | @Core.quant _ _ _ b y s body hb' hy _ cs cb =>
    cases hp with
    | recfcn => rcases hb' with h | h | h | h <;> cases h
    | bind h1 h2 hs hb =>
      have hS := den_pred_set cs hs a
      have hB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
        fun u => den_pred cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
      have hany : s ≠ .name "$any" := by rintro rfl; have := cs.not_any; simp at this
      rcases hb' with rfl | rfl | rfl | rfl <;> (rw [den, den] <;> first | exact hany | simp only [hS, hB])
  | @Core.unbound _ _ _ b y body _ _ _ hb' hy _ _ _ _ _ cb =>
    cases hp with
    | recfcn => rcases hb' with h | h | h <;> cases h
    | bind h1 h2 hs hb =>
      have hB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
        fun u => den_pred cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
      rcases hb' with rfl | rfl | rfl <;> (simp only [den, ↓reduceIte]; simp only [hB])
  | @Core.unread _ _ _ b y body hb' hy _ _ cb =>
    cases hp with
    | recfcn => rcases hb' with h | h <;> cases h
    | bind h1 h2 hs hb =>
      have hB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
        fun u => den_pred cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
      rcases hb' with rfl | rfl <;> (simp only [den, ↓reduceIte]; simp only [hB])
  | @Core.fcnX _ _ _ y Ss body hy _ cs cb =>
    cases hp with
    | bind h1 h2 hs hb =>
      have hS := den_pred_op a hs (fun hps e he => den_pred (cs e he) (hps e he) a) fun e he => (cs e he).not_lambda
      have hB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
        fun u => den_pred cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
      conv => lhs; rw [den]
      conv => rhs; rw [den]
      simp only [hS, hB]
  | @Core.letIn _ _ _ y d body hy _ cd cb _ =>
    cases hp with
    | letIn h1 h2 _ _ hd hb =>
      rw [den, den]; simp only [List.isEmpty_nil, ↓reduceIte]
      rw [den_pred cd hd a]
      exact den_pred cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
  | @Core.letSet _ _ _ y d body hy _ cd cb _ =>
    cases hp with
    | letIn h1 h2 _ _ hd hb =>
      rw [den, den]; simp only [List.isEmpty_nil, ↓reduceIte]
      rw [den_pred_set cd hd a]
      exact den_pred cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
  | @Core.letFcn _ _ _ y y' s' e' body hy _ _ hy' hyk hyR cs' cb' hself cb _ =>
    cases hp with
    | letIn h1 h2 _ _ hd hb =>
      cases hd with
      | bind g1 g2 hs hb' =>
        have hS := den_pred_set cs' hs a
        have hB : ∀ u : U, M.den ((y', .exp fun _ => u) :: ρ) e' = M.den ((y', .exp fun _ => u) :: ρ') e' :=
          fun u => den_pred cb' hb' (a.cons _ g1 g2 (nr hy').1 (nr hy').2)
        rw [den, den]; simp only [List.isEmpty_nil, ↓reduceIte, hS, hB]
        exact den_pred cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
  | @Core.letOp _ _ _ y ps d body hy hps hpr _ _ _ cd _ cs cb _ =>
    cases hp with
    | letIn h1 h2 hfp hxp hd hb =>
      rw [den, den]; simp only [List.isEmpty_iff, hps, ↓reduceIte]
      have hF : ∀ as, M.den (M.bindParams ps as ++ ρ) d = M.den (M.bindParams ps as ++ ρ') d := fun as =>
        by cases hs : θ.sets y
           · exact den_pred (cd hs) hd (a.append ps as hpr hfp hxp)
           · exact den_pred_set (cs hs) hd (a.append ps as hpr hfp hxp)
      simp only [hF]
      exact den_pred cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
  | .record cf =>
    cases hp with
    | record hf =>
      rw [den, den, denFields_eq, denFields_eq,
        List.map_congr_left (f := fun fe => M.den ρ fe.2) fun fe hfe => den_pred (cf fe hfe) (hf fe hfe) a]
  | .except _ cf ck cv =>
    cases hp with
    | except h1 h2 hg hk hv =>
      rw [den, den, denUpdates_eq, denUpdates_eq, den_pred cf hg a]
      congr 1; funext m; congr 1
      refine List.map_congr_left fun q hq => ?_
      rw [List.map_congr_left fun k' hk' => den_pred (ck q hq k' hk') (hk q hq k' hk') a]
      congr 1; funext old
      rw [den_pred (cv q hq) (hv q hq) (a.cons _ h1 h2 (by decide) (by decide))]
  | @Core.recfcn _ _ _ y g s b hy _ hg _ cs cb _ _ =>
    cases hp with
    | bind _ _ _ hb => cases hb with | letIn _ _ _ _ hd _ => cases hd with | name _ h => exact absurd rfl h
    | recfcn h1 h2 h3 h4 hs hb =>
      have hS := den_pred cs hs a
      have hsy : ("$self" == y) = false := by simp; rintro rfl; exact hy (by simp [reserved])
      have hL : ∀ (F u : U) (ρ₀ : Scope U), M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ₀)
          (.letIn g [] (.name "$self") b) =
          M.den ((g, .exp fun _ => F) :: (y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ₀) b := fun F u ρ₀ => by
        rw [den]; simp [den, List.lookup, hsy]
      have hB : ∀ (F u : U), M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ)
          (.letIn g [] (.name "$self") b) = M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ')
          (.letIn g [] (.name "$self") b) := fun F u => by
        rw [hL, hL]
        exact den_pred cb hb (((a.cons _ (ne_of_reserved a.hf (by simp [reserved])).symm
          (ne_of_reserved a.hx (by simp [reserved])).symm (by decide) (by decide)).cons _ h1 h2 (nr hy).1 (nr hy).2).cons
          _ h3 h4 (nr hg).1 (nr hg).2)
      rw [den, den]; simp only [hS, hB]
  | @Core.recfcnSet _ _ _ y g s b hy _ hg _ cs _ cb _ _ =>
    cases hp with
    | bind _ _ _ hb => cases hb with | letIn _ _ _ _ hd _ => cases hd with | name _ h => exact absurd rfl h
    | recfcn h1 h2 h3 h4 hs hb =>
      have hS := den_pred_set cs hs a
      have hsy : ("$self" == y) = false := by simp; rintro rfl; exact hy (by simp [reserved])
      have hL : ∀ (F u : U) (ρ₀ : Scope U), M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ₀)
          (.letIn g [] (.name "$self") b) =
          M.den ((g, .exp fun _ => F) :: (y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ₀) b := fun F u ρ₀ => by
        rw [den]; simp [den, List.lookup, hsy]
      have hB : ∀ (F u : U), M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ)
          (.letIn g [] (.name "$self") b) = M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ')
          (.letIn g [] (.name "$self") b) := fun F u => by
        rw [hL, hL]
        exact den_pred cb hb (((a.cons _ (ne_of_reserved a.hf (by simp [reserved])).symm
          (ne_of_reserved a.hx (by simp [reserved])).symm (by decide) (by decide)).cons _ h1 h2 (nr hy).1 (nr hy).2).cons
          _ h3 h4 (nr hg).1 (nr hg).2)
      rw [den, den]; simp only [hS, hB]
  | @Core.letRecNat _ _ _ g y γ a' b' body hg _ hy _ _ cI _ _ cb _ _ =>
    cases hp with
    | letIn h1 h2 _ _ hd hb =>
      unfold natRec at hd
      cases hd with
      | bind _ _ _ hb' => cases hb' with | letIn _ _ _ _ hd' _ => cases hd' with | name _ h => exact absurd rfl h
      | recfcn h1' h2' h3' h4' hS hI =>
        have hS' : M.den ρ (.name "Nat") = M.den ρ' (.name "Nat") := by
          cases hS with | name e1 e2 => rw [den, den, a.other _ e1 e2]
        have hsy : ("$self" == y) = false := by simp; rintro rfl; exact hy (by simp [reserved])
        have hL : ∀ (F u : U) (ρ₀ : Scope U), M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ₀)
            (.letIn g [] (.name "$self") (natIf y γ a' b')) =
            M.den ((g, .exp fun _ => F) :: (y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ₀) (natIf y γ a' b') :=
          fun F u ρ₀ => by rw [den]; simp [den, List.lookup, hsy]
        have hB : ∀ (F u : U), M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ)
            (.letIn g [] (.name "$self") (natIf y γ a' b')) = M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ')
            (.letIn g [] (.name "$self") (natIf y γ a' b')) := fun F u => by
          rw [hL, hL]
          exact den_pred cI hI (((a.cons _ (ne_of_reserved a.hf (by simp [reserved])).symm
            (ne_of_reserved a.hx (by simp [reserved])).symm (by decide) (by decide)).cons _ h1' h2' (nr hy).1 (nr hy).2).cons
            _ h3' h4' (nr hg).1 (nr hg).2)
        have hD : M.den ρ (natRec g y γ a' b') = M.den ρ' (natRec g y γ a' b') := by
          unfold natRec
          conv => lhs; rw [den]
          conv => rhs; rw [den]
          simp only [hS', hB]
        rw [den, den]; simp only [List.isEmpty_nil, ↓reduceIte]
        rw [hD]
        exact den_pred cb hb (a.cons _ h1 h2 (nr hg).1 (nr hg).2)
  | @Core.case _ _ _ arms other cg ca co =>
    cases hp with
    | case hg ha ho =>
      have hA := List.map_congr_left (l := arms) (f := fun q => (M.den ρ q.1, M.den ρ q.2))
        (g := fun q => (M.den ρ' q.1, M.den ρ' q.2)) fun q hq => by
          rw [den_pred (cg q hq) (hg q hq) a, den_pred (ca q hq) (ha q hq) a]
      have hO : ∀ o (ho' : o ∈ other), M.den ρ o = M.den ρ' o := fun o ho' => den_pred (co o ho') (ho o ho') a
      cases other with
      | none => rw [den, den, denArms_eq, denArms_eq, hA]
      | some o => rw [den, den, denArms_eq, denArms_eq, hA, hO o rfl]

/-- So does a set expression's. -/
theorem den_pred_set {O R : List _root_.String} {e : Expr} (cs : SetE θ O R e) {k f x} (hp : PredOnly f x k e)
    {ρ ρ' : Scope U} (a : PredAgree M k f x ρ ρ') : M.den ρ e = M.den ρ' e := by
  match cs with
  | .core ce => exact den_pred ce hp a
  | .domFcn cf => exact den_pred_op1 a hp (fun h' => den_pred_fcn cf h' a) cf.not_lambda
  | @SetE.domMap _ _ _ y s body hy _ cs cb =>
    have nr : ∀ {y}, y ∉ reserved → y ≠ "app" ∧ y ≠ "-" := fun hy =>
      ⟨ne_of_reserved hy (reserved_of_core (by simp [coreOps])), ne_of_reserved hy (reserved_of_core (by simp [coreOps]))⟩
    exact den_pred_op1 a hp (fun h' => by
      cases h' with
      | bind h1 h2 hs hb =>
        have hS := den_pred_set cs hs a
        have hB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
          fun u => den_pred cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
        rw [den, den]; simp only [hS, hB]) nofun
  | @SetE.mapApp _ _ _ y s body _ hy _ cs cb _ ca =>
    have nr : ∀ {y}, y ∉ reserved → y ≠ "app" ∧ y ≠ "-" := fun hy =>
      ⟨ne_of_reserved hy (reserved_of_core (by simp [coreOps])), ne_of_reserved hy (reserved_of_core (by simp [coreOps]))⟩
    exact den_pred_op2 a hp (fun h' => by
        cases h' with
        | bind h1 h2 hs hb =>
          have hS := den_pred_set cs hs a
          have hB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
            fun u => den_pred_set cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
          rw [den, den]; simp only [hS, hB])
      (fun h' => den_pred ca h' a) nofun ca.not_lambda
  | .recApp cfs ca =>
    exact den_pred_op2 a hp (fun h' => by
      cases h' with
      | record hf =>
        rw [den, den, denFields_eq, denFields_eq,
          List.map_congr_left (f := fun fe => M.den ρ fe.2) fun fe hfe => den_pred_set (cfs fe hfe) (hf fe hfe) a])
      (fun h' => den_pred ca h' a) nofun ca.not_lambda
  | .tupleApp cbs ca =>
    exact den_pred_op2 a hp (fun h' => den_pred_op a h' (fun hps e he => den_pred_set (cbs e he) (hps e he) a)
      fun e he => (cbs e he).not_lambda) (fun h' => den_pred ca h' a) nofun ca.not_lambda
  | .exceptApp cf ck cc _ ca =>
    exact den_pred_op2 a hp (fun h' => by
      cases h' with
      | except h1 h2 hg hk hv =>
        exact den_except1 (den_pred_part cf hg a) (den_pred ck (hk _ (.head _) _ (.head _)) a)
          fun u => den_pred_set cc (hv _ (.head _)) (a.cons _ h1 h2 (by decide) (by decide)))
      (fun h' => den_pred ca h' a) nofun ca.not_lambda
  | .exceptAtApp cf ck ca =>
    exact den_pred_op2 a hp (fun h' => by
      cases h' with
      | except h1 h2 hg hk hv =>
        exact den_except1 (den_pred_part cf hg a) (den_pred ck (hk _ (.head _) _ (.head _)) a)
          fun u => by simp [den, List.lookup])
      (fun h' => den_pred ca h' a) nofun ca.not_lambda
  | .name .. | .nat | .int | .string => cases hp with | name h1 h2 => rw [den, den, a.other _ h1 h2]
  | .subset ca | .seq ca => exact den_pred_op1 a hp (fun h' => den_pred_set ca h' a) ca.not_lambda
  | .funSet ca cb =>
    exact den_pred_op2 a hp (fun h' => den_pred_set ca h' a) (fun h' => den_pred_set cb h' a) ca.not_lambda cb.not_lambda
  | .setBin _ ca cb =>
    exact den_pred_op2 a hp (fun h' => den_pred_set ca h' a) (fun h' => den_pred_set cb h' a) ca.not_lambda cb.not_lambda
  | .product cargs =>
    exact den_pred_op a hp (fun hps e he => den_pred_set (cargs e he) (hps e he) a) fun e he => (cargs e he).not_lambda
  | .recordSet cf =>
    cases hp with
    | recordSet hf =>
      rw [den, den, denFields_eq, denFields_eq,
        List.map_congr_left (f := fun fe => M.den ρ fe.2) fun fe hfe => den_pred_set (cf fe hfe) (hf fe hfe) a]
  | .ite cp ca cb =>
    exact den_pred_op3 a hp (fun h' => den_pred cp h' a) (fun h' => den_pred_set ca h' a)
      (fun h' => den_pred_set cb h' a) cp.not_lambda ca.not_lambda cb.not_lambda
  | @SetE.case _ _ _ arms other cg ca co =>
    cases hp with
    | case hg ha ho =>
      have hA := List.map_congr_left (l := arms) (f := fun q => (M.den ρ q.1, M.den ρ q.2))
        (g := fun q => (M.den ρ' q.1, M.den ρ' q.2)) fun q hq => by
          rw [den_pred (cg q hq) (hg q hq) a, den_pred_set (ca q hq) (ha q hq) a]
      have hO : ∀ o (ho' : o ∈ other), M.den ρ o = M.den ρ' o := fun o ho' => den_pred_set (co o ho') (ho o ho') a
      cases other with
      | none => rw [den, den, denArms_eq, denArms_eq, hA]
      | some o => rw [den, den, denArms_eq, denArms_eq, hA, hO o rfl]
  | @SetE.filter _ _ _ y s body hy _ cs cb =>
    cases hp with
    | bind h1 h2 hs hb =>
      have hS := den_pred_set cs hs a
      have hB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
        fun u => den_pred cb hb (a.cons _ h1 h2 (ne_of_reserved hy (reserved_of_core (by simp [coreOps])))
          (ne_of_reserved hy (reserved_of_core (by simp [coreOps]))))
      rw [den, den]; simp only [hS, hB]
  | @SetE.unionMap _ _ _ y s body hy _ cs cb =>
    refine den_pred_op1 a hp (fun h' => ?_) nofun
    cases h' with
    | bind h1 h2 hs hb =>
      have hS := den_pred_set cs hs a
      have hB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
        fun u => den_pred_set cb hb (a.cons _ h1 h2 (ne_of_reserved hy (reserved_of_core (by simp [coreOps])))
          (ne_of_reserved hy (reserved_of_core (by simp [coreOps]))))
      rw [den, den]; simp only [hS, hB]
  | .prime ce => exact den_pred_op1 a hp (fun h' => den_pred_set ce h' a) ce.not_lambda
  | @SetE.letIn _ _ _ y d body hy _ cd cb _ =>
    cases hp with
    | letIn h1 h2 _ _ hd hb =>
      rw [den, den]; simp only [List.isEmpty_nil, ↓reduceIte]
      rw [den_pred cd hd a]
      exact den_pred_set cb hb (a.cons _ h1 h2 (ne_of_reserved hy (reserved_of_core (by simp [coreOps]))) (ne_of_reserved hy (reserved_of_core (by simp [coreOps]))))
  | @SetE.letSet _ _ _ y d body hy _ cd cb _ =>
    cases hp with
    | letIn h1 h2 _ _ hd hb =>
      rw [den, den]; simp only [List.isEmpty_nil, ↓reduceIte]
      rw [den_pred_set cd hd a]
      exact den_pred_set cb hb (a.cons _ h1 h2 (ne_of_reserved hy (reserved_of_core (by simp [coreOps]))) (ne_of_reserved hy (reserved_of_core (by simp [coreOps]))))
  | @SetE.letOp _ _ _ y ps d body hy hps hpr _ _ _ cd _ cs cb _ =>
    cases hp with
    | letIn h1 h2 hfp hxp hd hb =>
      rw [den, den]; simp only [List.isEmpty_iff, hps, ↓reduceIte]
      have hF : ∀ as, M.den (M.bindParams ps as ++ ρ) d = M.den (M.bindParams ps as ++ ρ') d := fun as =>
        by cases hs : θ.sets y
           · exact den_pred (cd hs) hd (a.append ps as hpr hfp hxp)
           · exact den_pred_set (cs hs) hd (a.append ps as hpr hfp hxp)
      simp only [hF]
      exact den_pred_set cb hb (a.cons _ h1 h2 (ne_of_reserved hy (reserved_of_core (by simp [coreOps]))) (ne_of_reserved hy (reserved_of_core (by simp [coreOps]))))
  | .unionEnum cbs =>
    refine den_pred_op1 a hp (fun h' => ?_) nofun
    exact den_pred_op a h' (fun hps e he => den_pred_set (cbs e he) (hps e he) a) fun e he => (cbs e he).not_lambda
  | .unionSet ca => exact den_pred_op1 a hp (fun h' => den_pred_set ca h' a) ca.not_lambda
  | @SetE.call _ O _ o args _ hargs hsets hnames hlam1 hlam2 hk _ _ =>
    cases hp with
    | pred hj hjk => exact den_pred_app a hj hjk
    | op ho hs hpa =>
      refine den_op_congr_lam (a.other o ho hs)
        (fun g hg => by cases hpa _ hg with | name h1 h2 => exact a.other g h1 h2) (fun e he => ?_)
        (fun qs b hm es => ?_)
      · cases hla : opArgLike O e
        · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he
          cases hkj : kindAt θ o j
          · exact den_pred (hargs j e hj hla hkj) (hpa e he) a
          · exact den_pred_set (hsets j e hj hla hkj) (hpa e he) a
        · cases e with
          | lambda => simp only [den]
          | name g => cases hpa _ he with | name h1 h2 => rw [den, den, a.other g h1 h2]
          | _ => simp [opArgLike] at hla
      · cases hpa _ hm with
        | lambda hfq hxq hb =>
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
          have hq := (hk j _ hj rfl).2.2
          have ha := a.append qs (es.map .exp) (fun q hq' => (hq q hq').1) hfq hxq
          cases hs : setAt θ o j
          · exact den_pred (hlam1 j qs b hj hs) hb ha
          · exact den_pred_set (hlam2 j qs b hj hs) hb ha

/-- So does a function's, kept unevaluated or not. -/
theorem den_pred_fcn {O R : List _root_.String} {e : Expr} (cf : FcnE θ O R e) {k f x} (hp : PredOnly f x k e)
    {ρ ρ' : Scope U} (a : PredAgree M k f x ρ ρ') : M.den ρ e = M.den ρ' e := by
  match cf with
  | .core ce => exact den_pred ce hp a
  | .name .. => cases hp with | name h1 h2 => rw [den, den, a.other _ h1 h2]
  | @FcnE.lit _ _ _ y s body hy _ _ cs cb _ =>
    have nr : y ≠ "app" ∧ y ≠ "-" :=
      ⟨ne_of_reserved hy (reserved_of_core (by simp [coreOps])), ne_of_reserved hy (reserved_of_core (by simp [coreOps]))⟩
    cases hp with
    | bind h1 h2 hs hb =>
      have hS := den_pred_set cs hs a
      have hB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
        fun u => den_pred cb hb (a.cons _ h1 h2 nr.1 nr.2)
      rw [den, den]; simp only [hS, hB]
  | .except _ cf _ ck cv =>
    cases hp with
    | except h1 h2 hg hk hv =>
      rw [den, den, denUpdates_eq, denUpdates_eq, den_pred_fcn cf hg a]
      congr 1; funext m; congr 1
      refine List.map_congr_left fun q hq => ?_
      rw [List.map_congr_left fun k' hk' => den_pred (ck q hq k' hk') (hk q hq k' hk') a]
      congr 1; funext old
      rw [den_pred (cv q hq) (hv q hq) (a.cons _ h1 h2 (by decide) (by decide))]

/-- So does a tuple's, a record's or a function's of set expressions. -/
theorem den_pred_part {O R : List _root_.String} {e : Expr} (cp : PartE θ O R e) {k f x} (hp : PredOnly f x k e)
    {ρ ρ' : Scope U} (a : PredAgree M k f x ρ ρ') : M.den ρ e = M.den ρ' e := by
  match cp with
  | .tuple cbs => exact den_pred_op a hp (fun hps e he => den_pred_set (cbs e he) (hps e he) a) fun e he => (cbs e he).not_lambda
  | .record cfs =>
    cases hp with
    | record hf =>
      rw [den, den, denFields_eq, denFields_eq,
        List.map_congr_left (f := fun fe => M.den ρ fe.2) fun fe hfe => den_pred_set (cfs fe hfe) (hf fe hfe) a]
  | @PartE.fcn _ _ _ y s body hy _ cs cb =>
    have nr : ∀ {y}, y ∉ reserved → y ≠ "app" ∧ y ≠ "-" := fun hy =>
      ⟨ne_of_reserved hy (reserved_of_core (by simp [coreOps])), ne_of_reserved hy (reserved_of_core (by simp [coreOps]))⟩
    cases hp with
    | bind h1 h2 hs hb =>
      have hS := den_pred cs hs a
      have hB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
        fun u => den_pred_set cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
      rw [den, den]; simp only [hS, hB]
  | @PartE.except _ _ _ _ kk cc cf ck cv _ =>
    cases hp with
    | except h1 h2 hg hk hv =>
      exact den_except1 (den_pred_part cf hg a) (den_pred ck (hk _ (.head _) kk (.head _)) a)
        fun u => den_pred_set cv (hv _ (.head _)) (a.cons _ h1 h2 (by decide) (by decide))
  | @PartE.letOp _ _ _ y ps d body hy hps hpr _ _ _ cd _ cs cb _ =>
    cases hp with
    | letIn h1 h2 hfp hxp hd hb =>
      rw [den, den]; simp only [List.isEmpty_iff, hps, ↓reduceIte]
      have hF : ∀ as, M.den (M.bindParams ps as ++ ρ) d = M.den (M.bindParams ps as ++ ρ') d := fun as =>
        by cases hs : θ.sets y
           · exact den_pred (cd hs) hd (a.append ps as hpr hfp hxp)
           · exact den_pred_set (cs hs) hd (a.append ps as hpr hfp hxp)
      simp only [hF]
      exact den_pred_part cb hb (a.cons _ h1 h2 (ne_of_reserved hy (reserved_of_core (by simp [coreOps]))) (ne_of_reserved hy (reserved_of_core (by simp [coreOps]))))
  | @PartE.exceptAt _ _ _ _ kk cf ck =>
    cases hp with
    | except h1 h2 hg hk hv =>
      exact den_except1 (den_pred_part cf hg a) (den_pred ck (hk _ (.head _) kk (.head _)) a)
        fun u => by simp [den, List.lookup]

/-- So does a tuple's, a record's or a function's of set expressions, or one kept unevaluated. -/
theorem den_pred_partL {O R : List _root_.String} {e : Expr} (cp : PartL θ O R e) {k f x} (hp : PredOnly f x k e)
    {ρ ρ' : Scope U} (a : PredAgree M k f x ρ ρ') : M.den ρ e = M.den ρ' e := by
  match cp with
  | .part cp => exact den_pred_part cp hp a
  | @PartL.fcn _ _ _ y s body hy _ cs cb =>
    have nr : ∀ {y}, y ∉ reserved → y ≠ "app" ∧ y ≠ "-" := fun hy =>
      ⟨ne_of_reserved hy (reserved_of_core (by simp [coreOps])), ne_of_reserved hy (reserved_of_core (by simp [coreOps]))⟩
    cases hp with
    | bind h1 h2 hs hb =>
      have hS := den_pred_set cs hs a
      have hB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
        fun u => den_pred_set cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
      rw [den, den]; simp only [hS, hB]

/-- So does a set of them. -/
theorem den_pred_partSet {O R : List _root_.String} {e : Expr} (cs : PartSetE θ O R e) {k f x} (hp : PredOnly f x k e)
    {ρ ρ' : Scope U} (a : PredAgree M k f x ρ ρ') : M.den ρ e = M.den ρ' e := by
  match cs with
  | .enum cbs =>
    exact den_pred_op a hp (fun hps e he => den_pred_part (cbs e he) (hps e he) a) fun e he => (cbs e he).not_lambda
  | .cup ca cb | .cap ca cb | .minus ca cb =>
    exact den_pred_op2 a hp (fun h' => den_pred_partSet ca h' a) (fun h' => den_pred_partSet cb h' a) ca.not_lambda cb.not_lambda

/-- So does a set of set expressions. -/
theorem den_pred_sets {O R : List _root_.String} {e : Expr} (cs : SetsE θ O R e) {k f x} (hp : PredOnly f x k e)
    {ρ ρ' : Scope U} (a : PredAgree M k f x ρ ρ') : M.den ρ e = M.den ρ' e := by
  match cs with
  | .lit cbs =>
    exact den_pred_op a hp (fun hps e he => den_pred_set (cbs e he) (hps e he) a) fun e he => (cbs e he).not_lambda
  | @SetsE.map _ _ _ y s body hy _ cs cb =>
    cases hp with
    | bind h1 h2 hs hb =>
      have hS := den_pred_set cs hs a
      have hB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
        fun u => den_pred_set cb hb (a.cons _ h1 h2 (ne_of_reserved hy (reserved_of_core (by simp [coreOps])))
          (ne_of_reserved hy (reserved_of_core (by simp [coreOps]))))
      rw [den, den]; simp only [hS, hB]

/-- So does a set of functions kept unevaluated. -/
theorem den_pred_partFun {O R : List _root_.String} {e : Expr} (cs : PartFunE θ O R e) {k f x} (hp : PredOnly f x k e)
    {ρ ρ' : Scope U} (a : PredAgree M k f x ρ ρ') : M.den ρ e = M.den ρ' e := by
  match cs with
  | .funCore ca cb =>
    exact den_pred_op2 a hp (fun h' => den_pred_set ca h' a) (fun h' => den_pred cb h' a) ca.not_lambda cb.not_lambda
  | .funSubset ca ct =>
    exact den_pred_op2 a hp (fun h' => den_pred_set ca h' a)
      (fun h' => den_pred_op1 a h' (fun h'' => den_pred_set ct h'' a) ct.not_lambda) ca.not_lambda nofun
  | .seqCore cb => exact den_pred_op1 a hp (fun h' => den_pred cb h' a) cb.not_lambda
  | .seqSubset ct =>
    exact den_pred_op1 a hp (fun h' => den_pred_op1 a h' (fun h'' => den_pred_set ct h'' a) ct.not_lambda) nofun

/-- So does a set of them, or a set of functions kept unevaluated. -/
theorem den_pred_partMem {O R : List _root_.String} {e : Expr} (cs : PartMemE θ O R e) {k f x} (hp : PredOnly f x k e)
    {ρ ρ' : Scope U} (a : PredAgree M k f x ρ ρ') : M.den ρ e = M.den ρ' e := by
  match cs with
  | .sets cs => exact den_pred_partSet cs hp a
  | .fun cs => exact den_pred_partFun cs hp a
  | .capFun ca cb | .minusFun ca cb =>
    exact den_pred_op2 a hp (fun h' => den_pred_partSet ca h' a) (fun h' => den_pred_partFun cb h' a) ca.not_lambda cb.not_lambda
end

omit h in
/-- Parameters bound to expressions, where the call is. -/
theorem EnvRep.zip {w N} {O R O₀ R₀ : List _root_.String} {ρ ρ₀ : Env} {ρ' ρ₀' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (r0 : EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀') :
    ∀ (ps : List _root_.String) (args : List Expr), (∀ p ∈ ps, p ∉ reserved) → (∀ p ∈ ps, p ∉ R₀) →
    (∀ a ∈ args, Core θ O R a) → (∀ p ∈ ps, θ.Free p) → EnvRep M ι θ Δ w N O₀ R₀ (ps.zip (args.map fun a => Def.expr a ρ) ++ ρ₀)
      (ps.zip (args.map fun a => Meaning.exp (M.den ρ' a)) ++ ρ₀')
  | [], _, _, _, _, _ => r0
  | _ :: _, [], _, _, _, _ => r0
  | p :: ps, a :: args, hp, hpR, ca, hfr =>
    .expr (hp p (.head _)) (hpR p (.head _)) (ca a (.head _)) hr
      (EnvRep.zip hr r0 ps args (fun q hq => hp q (.tail _ hq)) (fun q hq => hpR q (.tail _ hq))
        (fun b hb => ca b (.tail _ hb)) (fun q hq => hfr q (.tail _ hq))) (hfr p (.head _))

omit h in
/-- An argument that is no operator's name ref passes as an expression. -/
theorem arg_expr {O' w n N O R} {ρ : Env} {ρ' : Scope U} (hw : w.defs = Δ) (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    {a : Expr} (ca : Core θ O R a) : (tie O' w n).arg ρ a = .expr a ρ := by
  cases ca with
  | @name _ _ g hgr _ hg hgR =>
    rcases hr.lookup hgr with ⟨h1, -⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
      ⟨_, _, _, _, -, -, -, hx⟩ | ⟨_, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, _, -, -, -, -, -, hx, -⟩ |
      ⟨_, _, _, _, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, -, -, hx⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, hx⟩
    · simp [Ctx.arg, tie_w, hw, h1]
    · simp [Ctx.arg, tie_w, hw, h1]
    · simp [Ctx.arg, tie_w, hw, h1]
    · exact absurd hx hg
    · exact absurd hx hg
    · exact absurd hx hg
    · exact absurd hx hg
    · exact absurd hx hgR
    · exact absurd hx hgR
  | _ => simp [Ctx.arg]

omit h in
theorem denArgs_exp {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
    ∀ {args : List Expr}, (∀ a ∈ args, Core θ O R a) → M.denArgs ρ' args = args.map fun a => .exp (M.den ρ' a)
  | [], _ => by rw [denArgs]; rfl
  | a :: args, ca => by
    have ih := denArgs_exp hr (fun b hb => ca b (.tail _ hb))
    cases ca a (.head _) with
    | @name _ _ g hgr _ hg hgR =>
      rcases hr.lookup hgr with ⟨-, h2, -⟩ | ⟨_, _, -, h2, -⟩ | ⟨_, _, _, _, _, -, h2, -⟩ |
        ⟨_, _, _, _, -, -, -, hx⟩ | ⟨_, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, _, -, -, -, -, -, hx, -⟩ |
        ⟨_, _, _, _, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, -, -, hx⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, hx⟩
      · simp [denArgs, h2, ih]
      · simp [denArgs, h2, ih]
      · simp [denArgs, h2, ih]
      · exact absurd hx hg
      · exact absurd hx hg
      · exact absurd hx hg
      · exact absurd hx hg
      · exact absurd hx hgR
      · exact absurd hx hgR
    | _ => simp [denArgs, ih]

omit h in
/-- A set expression passed to an operator, not the name of an operator
with parameters, is passed as its meaning. -/
theorem SetE.denArgs {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {a : Expr}
    (cs : SetE θ O R a) (hop : ∀ g, a = .name g → ∀ ps d ρ₀, (ρ.lookup g <|> Δ.lookup g) = some (.op ps d ρ₀) → ps = []) :
    M.denArgs ρ' [a] = [.exp (M.den ρ' a)] := by
  have nop : ∀ g, a = .name g → ∀ f, ρ'.lookup g ≠ some (.op f) := fun g hg f hf => by
    subst hg
    have hres : g ∉ reserved → False := fun hgr => by
      rcases hr.lookup hgr with ⟨-, h2, -⟩ | ⟨_, _, -, h2, -⟩ | ⟨_, _, _, _, _, -, h2, -⟩ |
        ⟨ps, d, ρ₀, _, h1, -, ⟨_, _, _, _, _, hps, -⟩, -⟩ | ⟨_, _, _, _, _, -, h2, -⟩ | ⟨_, _, _, -, -, -, h2, -⟩ |
        ⟨_, _, _, _, _, _, _, _, -, h2, -⟩ | ⟨_, _, -, hxO, hR⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, hR⟩
      all_goals first | (rw [h2] at hf; cases hf) | skip
      · exact hps (hop g rfl ps d ρ₀ h1)
      all_goals cases cs with
        | core ce => cases ce with | name _ _ _ hxR => exact hxR hR
        | name _ _ hxR => exact hxR hR
        | nat | int | string => exact hgr (by decide)
    cases cs with
    | core ce => cases ce with | name hgr => exact hres hgr
    | name hgr => exact hres hgr
    | nat | int | string =>
      rw [(hr.lookup_op (by simp [reserved]) (by decide) (by decide)).2] at hf; cases hf
  cases a with
  | lambda ps b => exact absurd rfl (cs.not_lambda ps b)
  | name g =>
    simp only [Model.denArgs]
    split
    · rename_i f e; exact absurd e (nop g rfl f)
    · rfl
  | _ => simp only [Model.denArgs]

omit h in
theorem opsIn_nil : ∀ (ps : List _root_.String), opsIn ps [] = []
  | [] => rfl
  | _ :: _ => rfl

omit h in
theorem opsIn_cons (p : _root_.String) (ps : List _root_.String) (ks : List Bool) :
    opsIn (p :: ps) ks = if ks.headD false then p :: opsIn ps ks.tail else opsIn ps ks.tail := by
  cases ks <;> simp [opsIn, opsIn_nil]

omit h in
/-- Of kinds none of which is an operator, no parameter is one. -/
theorem opsIn_none : ∀ {ps : List _root_.String} {ks : List Bool}, (∀ j, ks.getD j false = false) → opsIn ps ks = []
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, k :: _, h => by
    have : k = false := by simpa using h 0
    subst this; simp only [opsIn, Bool.false_eq_true, ↓reduceIte]; exact opsIn_none fun j => by simpa using h (j + 1)

omit h in
theorem getD_tail (ks : List Bool) (j : _root_.Nat) : ks.tail.getD j false = ks.getD (j + 1) false := by
  cases ks <;> simp

omit h in
theorem fits_nil : ∀ {as : List (Arg U)}, Fits [] as → ∃ es : List (Exp U), as = es.map .exp
  | [], _ => ⟨[], rfl⟩
  | a :: as, h => by
    obtain ⟨e, rfl⟩ := h 0 a rfl rfl
    obtain ⟨es, rfl⟩ := fits_nil (as := as) fun j b hb hk => h (j + 1) b hb rfl
    exact ⟨e :: es, rfl⟩

omit h in
theorem fits_cons {ks : List Bool} {a : Arg U} {as : List (Arg U)} (h0 : ks.headD false = false → ∃ e, a = .exp e)
    (h : Fits ks.tail as) : Fits ks (a :: as) := by
  intro j b hb hk
  cases j with
  | zero => cases hb; exact h0 (by cases ks <;> simpa using hk)
  | succ j => exact h j b hb (by rw [getD_tail]; exact hk)

omit h in
theorem bindParams_cons_exp (p : _root_.String) (ps : List _root_.String) (e : Exp U) (as : List (Arg U)) :
    M.bindParams (p :: ps) (.exp e :: as) = (p, .exp e) :: M.bindParams ps as := by
  simp [bindParams, Nat.add_sub_add_right]

omit h in
theorem bindParams_cons_op (p : _root_.String) (ps : List _root_.String) (f : List (Exp U) → Exp U)
    (as : List (Arg U)) :
    M.bindParams (p :: ps) (.op f :: as) = (p, .op fun bs => f (bs.map (Arg.toExp M))) :: M.bindParams ps as := by
  simp [bindParams, Nat.add_sub_add_right]

omit h in
theorem denArgs_cons_lambda (ρ' : Scope U) (qs : List _root_.String) (b : Expr) (args : List Expr) :
    M.denArgs ρ' (.lambda qs b :: args) =
      .op (fun as => M.den (M.bindParams qs (as.map .exp) ++ ρ') b) :: M.denArgs ρ' args := by
  simp [denArgs]

omit h in
theorem denArgs_cons_name_op {ρ' : Scope U} {g : _root_.String} {f : List (Arg U) → Exp U}
    (hg : ρ'.lookup g = some (.op f)) (args : List Expr) :
    M.denArgs ρ' (.name g :: args) = .op (fun as => f (as.map .exp)) :: M.denArgs ρ' args := by
  simp [denArgs, hg]

omit h in
theorem denArgs_cons_name_exp {ρ' : Scope U} {g : _root_.String} {e : Exp U}
    (hg : ρ'.lookup g = some (.exp e)) (args : List Expr) :
    M.denArgs ρ' (.name g :: args) = .exp (M.den ρ' (.name g)) :: M.denArgs ρ' args := by
  simp [denArgs, hg]

omit h in
theorem denArgs_cons_core {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {a : Expr}
    (ca : Core θ O R a) (args : List Expr) : M.denArgs ρ' (a :: args) = .exp (M.den ρ' a) :: M.denArgs ρ' args := by
  cases ca with
  | @name _ _ g hgr _ hg hgR =>
    rcases hr.lookup hgr with ⟨-, h2, -⟩ | ⟨_, _, -, h2, -⟩ | ⟨_, _, _, _, _, -, h2, -⟩ |
      ⟨_, _, _, _, -, -, -, hx⟩ | ⟨_, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, _, -, -, -, -, -, hx, -⟩ |
      ⟨_, _, _, _, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, -, -, hx⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, hx⟩
    · simp [denArgs, h2]
    · simp [denArgs, h2]
    · simp [denArgs, h2]
    · exact absurd hx hg
    · exact absurd hx hg
    · exact absurd hx hg
    · exact absurd hx hg
    · exact absurd hx hgR
    · exact absurd hx hgR
  | _ => simp [denArgs]

omit h in
theorem arg_lambda {O' w n} (ρ : Env) (qs : List _root_.String) (b : Expr) :
    (tie O' w n).arg ρ (.lambda qs b) = .op qs b ρ := by
  simp [Ctx.arg]

omit h in
theorem arg_name_op {O' w n} (hw : w.defs = Δ) {ρ : Env} {g : _root_.String} {ps : List _root_.String} {d : Expr}
    {ρ₀ : Env} (h1 : (ρ.lookup g <|> Δ.lookup g) = some (.op ps d ρ₀)) (hps : ps ≠ []) :
    (tie O' w n).arg ρ (.name g) = .op ps d ρ₀ := by
  obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_ne_nil hps
  simp [Ctx.arg, tie_w, hw, h1]

omit h in
theorem arg_name_expr {O' w n} (hw : w.defs = Δ) {ρ : Env} {g : _root_.String} {d : Def}
    (h1 : (ρ.lookup g <|> Δ.lookup g) = some d) (hd : ∀ p ps e ρ₀, d ≠ .op (p :: ps) e ρ₀) :
    (tie O' w n).arg ρ (.name g) = .expr (.name g) ρ := by
  simp only [Ctx.arg, tie_w, hw, h1]
  split
  · rename_i h; cases h; exact absurd rfl (hd _ _ _ _)
  · rfl

omit h in
/-- A built-in set as an argument: ref passes the name as an expression, as it does a name `Core`. -/
theorem arg_builtin {O' w n N O R} {ρ : Env} {ρ' : Scope U} (hw : w.defs = Δ) (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    {g : _root_.String} (hg : g ∈ ["Nat", "Int", "STRING"]) : (tie O' w n).arg ρ (.name g) = .expr (.name g) ρ := by
  have hres : g ∈ reserved := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl | rfl <;> simp [reserved]
  have hs : g ≠ "$self" := by rintro rfl; simp at hg
  have h1 := (hr.lookup_prelude hres hs).1
  simp only [Ctx.arg, tie_w, hw, h1]

omit h in
/-- A built-in set as an argument is `denArgs`' expression. -/
theorem denArgs_cons_builtin {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    {g : _root_.String} (hg : g ∈ ["Nat", "Int", "STRING"]) (args : List Expr) :
    M.denArgs ρ' (.name g :: args) = .exp (M.den ρ' (.name g)) :: M.denArgs ρ' args := by
  have hres : g ∈ reserved := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl | rfl <;> simp [reserved]
  have hs : g ≠ "$self" := by rintro rfl; simp at hg
  have h2 := (hr.lookup_prelude hres hs).2
  have hp : ρ'.lookup g = none := by
    rw [h2]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> rfl
  simp [denArgs, hp]

omit h in
/-- An argument that is no operator, a name `Core` or a built-in set: ref passes it as an expression. -/
theorem arg_expr' {O' w n N O R} {ρ : Env} {ρ' : Scope U} (hw : w.defs = Δ) (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    {a : Expr} (hn : ∀ g, a = .name g → g ∉ ["Nat", "Int", "STRING"] → Core θ O R a) (hl : opArgLike O a = false) :
    (tie O' w n).arg ρ a = .expr a ρ := by
  cases a with
  | name g =>
    by_cases hg : g ∈ ["Nat", "Int", "STRING"]
    · exact arg_builtin hw hr hg
    · exact arg_expr hw hr (hn g rfl hg)
  | lambda => simp [opArgLike] at hl
  | _ => simp [Ctx.arg]

omit h in
theorem denArgs_cons' {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {a : Expr}
    (hn : ∀ g, a = .name g → g ∉ ["Nat", "Int", "STRING"] → Core θ O R a) (hl : opArgLike O a = false) (args : List Expr) :
    M.denArgs ρ' (a :: args) = .exp (M.den ρ' a) :: M.denArgs ρ' args := by
  cases a with
  | name g =>
    by_cases hg : g ∈ ["Nat", "Int", "STRING"]
    · exact denArgs_cons_builtin hr hg args
    · exact denArgs_cons_core hr (hn g rfl hg) args
  | lambda => simp [opArgLike] at hl
  | _ => simp [denArgs]

omit h in
/-- The arguments `den` gives an operator of parameter kinds `ks`, called
as the fragment does, fit them. -/
theorem fits_denArgs {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
    ∀ (ks : List Bool) (args : List Expr), (∀ a ∈ args, ∀ g, a = .name g → opArgLike O a = false → g ∉ ["Nat", "Int", "STRING"] → Core θ O R a) →
    (∀ j a, args[j]? = some a → opArgLike O a = true → ks.getD j false = true) → Fits ks (M.denArgs ρ' args)
  | _, [], _, _ => fun j b hb => by simp [denArgs] at hb
  | ks, a :: args, ca, hk => by
    cases hla : opArgLike O a
    · rw [denArgs_cons' hr (fun g e hg => ca a (.head _) g e hla hg) hla]
      exact fits_cons (fun _ => ⟨_, rfl⟩) (fits_denArgs hr ks.tail args (fun b hb => ca b (.tail _ hb))
        fun j b hb h' => by rw [getD_tail]; exact hk (j + 1) b hb h')
    · have := hk 0 a rfl hla
      have hd : ∃ x, M.denArgs ρ' (a :: args) = x :: M.denArgs ρ' args := by
        cases a <;> simp [denArgs]
      obtain ⟨x, hx⟩ := hd
      rw [hx]
      exact fits_cons (fun h0 => absurd this (by cases ks <;> simp_all))
        (fits_denArgs hr ks.tail args (fun b hb => ca b (.tail _ hb))
          fun j b hb h' => by rw [getD_tail]; exact hk (j + 1) b hb h')

omit h in
/-- A call's parameters bound to its arguments, ref's way and `den`'s,
where the arguments fit the parameters' kinds `ks`: an expression to an
expression, `LAMBDA` or an operator's name to that operator. The
operator parameters are then operators, of `O`. -/
theorem EnvRep.zipCall {O' w n N} {O R O₀ R₀ : List _root_.String} {ρ ρ₀ : Env} {ρ' ρ₀' : Scope U}
    (hw : w.defs = Δ) (hr : EnvRep M ι θ Δ w N O R ρ ρ') (r0 : EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀') :
    ∀ (ps : List _root_.String) (ks : List Bool) (args : List Expr) (sa : _root_.Nat → Bool), ps.length = args.length →
    (∀ p ∈ ps, p ∉ reserved) → (∀ p ∈ ps, p ∉ R₀) → (∀ p ∈ opsIn ps ks, ∀ j, kindAt θ p j = false) →
    (∀ j a, args[j]? = some a → opArgLike O a = false → ks.getD j false = false → Core θ O R a) →
    (∀ j a, args[j]? = some a → opArgLike O a = false → ks.getD j false = true → SetE θ O R a) →
    (∀ a ∈ args, ∀ g, a = .name g → opArgLike O a = false → g ∉ ["Nat", "Int", "STRING"] → Core θ O R a) →
    (∀ j qs b, args[j]? = some (.lambda qs b) → sa j = false → Core θ O R b) →
    (∀ j qs b, args[j]? = some (.lambda qs b) → sa j = true → SetE θ O R b) →
    (∀ j p, ps[j]? = some p → sa j = true → θ.sets p = true ∧ θ.recs p = false) →
    (∀ j a, args[j]? = some a → opArgLike O a = true → ks.getD j false = true ∧ OpArgOk θ R a) →
    (∀ p ∈ ps, θ.Free p) → (θ.cdotU = true → ∀ a ∈ args, opArgLike O a = false) →
    EnvRep M ι θ Δ w N (opsIn ps ks ++ O₀) R₀ (ps.zip (args.map ((tie O' w n).arg ρ)) ++ ρ₀)
      (M.bindParams ps (M.denArgs ρ' args) ++ ρ₀')
  | [], _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simpa [opsIn, bindParams, denArgs] using r0
  | [], _, _ :: _, _, hl, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at hl
  | _ :: _, _, [], _, hl, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at hl
  | p :: ps, ks, a :: args, sa, hl, hp, hpR, hfo, ca1, ca2, ca3, cl1, cl2, hlk, hk, hfr, hna => by
    have ih := EnvRep.zipCall (O' := O') (n := n) hw hr r0 ps ks.tail args (fun j => sa (j + 1)) (by simpa using hl)
      (fun q hq => hp q (.tail _ hq)) (fun q hq => hpR q (.tail _ hq))
      (fun q hq => hfo q (by rw [opsIn_cons]; split <;> simp_all))
      (fun j b hb h' h'' => by rw [getD_tail] at h''; exact ca1 (j + 1) b hb h' h'')
      (fun j b hb h' h'' => by rw [getD_tail] at h''; exact ca2 (j + 1) b hb h' h'')
      (fun b hb => ca3 b (.tail _ hb)) (fun j qs b hb h' => cl1 (j + 1) qs b hb h')
      (fun j qs b hb h' => cl2 (j + 1) qs b hb h') (fun j q hq h' => hlk (j + 1) q hq h')
      (fun j b hb h' => by rw [getD_tail]; exact hk (j + 1) b hb h')
      (fun q hq => hfr q (.tail _ hq)) (fun h b hb => hna h b (.tail _ hb))
    have hp0 := hp p (.head _)
    have hcd0 : opArgLike O a = true → θ.cdotU = false := fun hla => by
      cases hc : θ.cdotU
      · rfl
      · exact absurd (hna hc a (.head _)) (by simp [hla])
    have hpR0 := hpR p (.head _)
    simp only [List.map_cons, List.zip_cons_cons, List.cons_append]
    rw [opsIn_cons]
    cases hla : opArgLike O a
    · have ca3' : ∀ g, a = .name g → g ∉ ["Nat", "Int", "STRING"] → Core θ O R a := fun g e hg => ca3 a (.head _) g e hla hg
      rw [arg_expr' hw hr ca3' hla, denArgs_cons' hr ca3' hla, bindParams_cons_exp]
      cases hk0 : ks.headD false
      · exact .expr hp0 hpR0 (ca1 0 a rfl hla (by cases ks <;> simpa using hk0)) hr ih (hfr p (.head _))
      · exact .setExpr hp0 hpR0 (ca2 0 a rfl hla (by cases ks <;> simpa using hk0)) hr ih (hfr p (.head _))
    · obtain ⟨hk0, hok⟩ := hk 0 a rfl hla
      have hk0' : ks.headD false = true := by cases ks <;> simpa using hk0
      have hfoP : ∀ j, kindAt θ p j = false := hfo p (by rw [opsIn_cons, hk0']; exact .head _)
      simp only [hk0', ↓reduceIte, List.cons_append]
      cases a with
      | lambda qs b =>
        obtain ⟨hqs, hq⟩ := hok
        rw [arg_lambda, denArgs_cons_lambda, bindParams_cons_op]
        refine .op hp0 hqs (fun q hq' => (hq q hq').1) (fun q hq' => (hq q hq').2) (ks := []) (kf := [])
          (fun j hj => by rw [hfoP j] at hj; cases hj) (by simp [opsIn_nil])
          (fun j q _ h' => by simp [setAt, hfoP j] at h') (.inl ?_)
          (by
            rw [opsIn_nil]
            cases hs0 : sa 0
            · exact .of_core (cl1 0 qs b rfl hs0)
            · obtain ⟨hs, hrc⟩ := hlk 0 p rfl hs0
              exact OpBody.mk (fun h' => by simp [hs] at h') (fun _ => hrc) (fun _ => cl2 0 qs b rfl hs0)) hr ih (hcd0 hla)
        intro as hf
        obtain ⟨es, rfl⟩ := fits_nil hf
        simp only [List.map_map]
        rfl
      | name g =>
        obtain ⟨hgr, hgN, hgR, hgs⟩ := hok
        have hgO : g ∈ O := by simpa [opArgLike] using hla
        rcases hr.lookup hgr with ⟨-, -, hn⟩ | ⟨v, u, h1, h2, -⟩ | ⟨_, _, d, ρ₁, ρ₁', h1, h2, -⟩ |
          ⟨ps', d', ρ₁, G', h1, h2, ⟨O₁, R₁, ks₁, kf₁, ρ₁', hps', hp', hpR', hks₁, hfo₁, -, hG', cd', r1, -⟩, -⟩ |
          ⟨_, _, d, ρ₁, ρ₁', h1, h2, -⟩ | ⟨_, _, _, -, -, -, -, -, -, hx⟩ |
          ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, hx⟩ | ⟨_, _, -, -, hx⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, hx⟩
        · exact absurd hgO hn
        · rw [arg_name_expr hw h1 (by intros; exact nofun), denArgs_cons_name_exp h2, bindParams_cons_exp]
          exact .setExpr hp0 hpR0 (.name hgr hgN hgR) hr ih (hfr p (.head _))
        · rw [arg_name_expr hw h1 (by intros; exact nofun), denArgs_cons_name_exp h2, bindParams_cons_exp]
          exact .setExpr hp0 hpR0 (.name hgr hgN hgR) hr ih (hfr p (.head _))
        · rw [arg_name_op hw h1 hps', denArgs_cons_name_op h2, bindParams_cons_op]
          refine .op hp0 hps' hp' hpR' (ks := ks₁) (kf := []) (fun j hj => by rw [hfoP j] at hj; cases hj) hfo₁
            (fun j q _ h' => by simp [setAt, hfoP j] at h') ?_ (.of_core (cd'.core hgs)) r1 ih (hcd0 hla)
          rcases hG' with hG'' | ⟨h0, hrc, -, i, T, H, hGH, hT, hf, hv⟩
          · refine .inl fun as hf => ?_
            obtain ⟨es, rfl⟩ := fits_nil hf
            simp only [List.map_map]
            exact hG'' _ fun j b hb _ => by
              simp only [List.getElem?_map, Option.map_eq_some_iff] at hb
              obtain ⟨e, -, rfl⟩ := hb; exact ⟨_, rfl⟩
          · refine .inr ⟨h0, hrc, .core (cd'.core hgs), i, T, H, fun ⟨as, m⟩ hf => ?_, hT, hf, hv⟩
            obtain ⟨es, hes⟩ := fits_nil hf
            subst hes
            simp only [List.map_map]
            exact hGH (_, m) fun j b hb _ => by
              simp only [List.getElem?_map, Option.map_eq_some_iff] at hb
              obtain ⟨e, -, rfl⟩ := hb; exact ⟨_, rfl⟩
        · rw [arg_name_expr hw h1 (by intros; exact nofun), denArgs_cons_name_exp h2, bindParams_cons_exp]
          exact .setExpr hp0 hpR0 (.name hgr hgN hgR) hr ih (hfr p (.head _))
        · exact absurd hx.1 hgR
        · exact absurd hx hgR
        · exact absurd hx hgR
        · exact absurd hx hgR
      | _ => simp [opArgLike] at hla

omit h in
/-- A call of an operator bound as `EnvRep` binds operators: its body,
where ref evaluates it, of the fragment, the environment ref evaluates
it in standing for the scope `den` does. -/
theorem EnvRep.callBound {O' w n N O R o} {args : List Expr} {ρ : Env} {ρ' : Scope U} (hw : w.defs = Δ)
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hargs : ArgFit θ O R o args)
    (hlam : LamFit θ O R o args)
    (hk : ∀ j a, args[j]? = some a → opArgLike O a = true → kindAt θ o j = true ∧ OpArgOk θ R a)
    (hna : θ.cdotU = true → ∀ a ∈ args, opArgLike O a = false)
    {ps d ρ₀ G} (h2 : ρ'.lookup o = some (.op G)) (hb : OpBound M ι θ Δ w N o ps d ρ₀ G)
    (hl : ps.length = args.length) :
    ∃ O₁ R₁ σ', OpBody θ o O₁ R₁ d ∧ EnvRep M ι θ Δ w N O₁ R₁ (ps.zip (args.map ((tie O' w n).arg ρ)) ++ ρ₀) σ' ∧
      (M.den ρ' (.op o args) = M.den σ' d ∨
        (ρ₀ = [] ∧ (∃ y, θ.recs y = true ∧ cyclic? Δ y = true ∧ Δ.lookup y = some (.op ps d [])) ∧ FinSet θ O₁ R₁ d ∧
          ∃ (i : _root_.Nat) (T : (_root_.Nat × List (Arg U) × Moment U → U) → _root_.Nat × List (Arg U) × Moment U → U) (H : _root_.Nat × List (Arg U) × Moment U → U),
          (∀ m, M.den ρ' (.op o args) m = H (i, M.denArgs ρ' args, m)) ∧
          (∀ b v, fixedAt T (N + θ.shift w) b = some v → H b = v) ∧
          ∀ j, j < N → ∀ H' : _root_.Nat × List (Arg U) × Moment U → U, (∀ b v, fixedAt T (j + θ.shift w) b = some v → H' b = v) →
            ∃ σ'', EnvRep M ι θ Δ w j O₁ R₁ (ps.zip (args.map ((tie O' w n).arg ρ)) ++ ρ₀) σ'' ∧
              ∀ m, M.den σ'' d m = T H' (i, M.denArgs ρ' args, m))) := by
  obtain ⟨O₀, R₀, ks, kf, ρ₀', -, hp, hpR, hks, hfo, hsl, hG, cd, r0, hfr⟩ := hb
  have hk' : ∀ j a, args[j]? = some a → opArgLike O a = true →
      (ks.getD j false = true ∧ kf.getD j false = true) ∧ OpArgOk θ R a :=
    fun j a h1 h2 => by have := hk j a h1 h2; exact ⟨hks j this.1, this.2⟩
  obtain ⟨hc1, hc2, hc3⟩ := hargs
  have ha1 : ∀ j a, args[j]? = some a → opArgLike O a = false → ks.getD j false = false → Core θ O R a :=
    fun j a h1 h2 h3 => hc1 j a h1 h2 (by
      cases hkj : kindAt θ o j
      · rfl
      · exact absurd ((hks j hkj).1) (by rw [h3]; exact Bool.false_ne_true))
  have ha2 : ∀ j a, args[j]? = some a → opArgLike O a = false → ks.getD j false = true → SetE θ O R a :=
    fun j a h1 h2 _ => by
      cases hkj : kindAt θ o j
      · exact .core (hc1 j a h1 h2 hkj)
      · exact hc2 j a h1 h2 hkj
  refine ⟨_, _, _, cd, hr.zipCall hw r0 ps ks args (setAt θ o) hl hp hpR hfo ha1 ha2 hc3 hlam.1 hlam.2 hsl
    (fun j a h1 h2 => ⟨(hk' j a h1 h2).1.1, (hk' j a h1 h2).2⟩) hfr hna, ?_⟩
  rcases hG with hG | ⟨rfl, hrc, hfin, i, T, H, hGH, hT, hf, hv⟩
  · refine .inl ?_
    rw [den, h2]
    exact hG _ (fits_denArgs hr kf args hc3 fun j a h1 h2 => (hk' j a h1 h2).1.2)
  · refine .inr ⟨rfl, hrc, hfin, i, T, H, fun m => by rw [den, h2]; exact hGH (_, m) (fits_denArgs hr kf args hc3 fun j a h1 h2 => (hk' j a h1 h2).1.2), hf, fun j hj G' hG' => ?_⟩
    obtain ⟨Δ'', hD, e⟩ := hv (j + θ.shift w) (by omega) G' hG'
    exact ⟨_, (hr.mono (Nat.le_of_lt hj)).zipCall hw (.nil hD r0.nil_clean) ps ks args (setAt θ o) hl hp hpR hfo ha1 ha2 hc3 hlam.1 hlam.2 hsl
      (fun j a h1 h2 => ⟨(hk' j a h1 h2).1.1, (hk' j a h1 h2).2⟩) hfr hna,
      fun m => e (M.denArgs ρ' args, m)⟩

omit h in
theorem den_op {ρ' : Scope U} {o : _root_.String} {args : List Expr}
    (ho : o ∉ ["'", "UNCHANGED", "[A]_", "<<A>>_", "ENABLED", "\\cdot"])
    (l2 : ρ'.lookup o = none) (m : Moment U) : M.den ρ' (.op o args) m = M.op o (args.map (M.den ρ' · m)) := by
  rw [den, l2]; simp only
  rw [prim_op ho _, denList_eq]
  simp only [List.map_map]; rfl

omit h in
theorem den_coreOp {ρ' : Scope U} {o : _root_.String} {args : List Expr} (ho : o ∈ coreOps)
    (l2 : ρ'.lookup o = none) (m : Moment U) : M.den ρ' (.op o args) m = M.op o (args.map (M.den ρ' · m)) :=
  den_op (fun hm => by
      simp only [coreOps, List.mem_cons, List.not_mem_nil, or_false] at ho hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ho) l2 m

omit h in
theorem den_setOp {ρ' : Scope U} {o : _root_.String} {args : List Expr} (ho : o ∈ setOps)
    (l2 : ρ'.lookup o = none) (m : Moment U) : M.den ρ' (.op o args) m = M.op o (args.map (M.den ρ' · m)) :=
  den_op (fun hm => by
      simp only [setOps, List.mem_cons, List.not_mem_nil, or_false] at ho hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ho) l2 m

omit h in
theorem setBin_setOps {o : _root_.String} (ho : o ∈ ["\\cup", "\\cap", "\\"]) : o ∈ setOps := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> decide

omit h in
theorem setOp_reserved : ∀ o ∈ setOps, o ∈ reserved ∧ o ∉ prelude.map (·.1) := by decide

omit h in
theorem setOp_ne_self {o : _root_.String} (ho : o ∈ setOps) : o ≠ "$self" := by
  rintro rfl; revert ho; decide

omit h in
theorem pre_ne_self {o : _root_.String} {k : _root_.Nat} (ho : (o, k) ∈ preOps) : o ≠ "$self" := by
  rintro rfl; simp [preOps] at ho

omit h in
theorem den_pre {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {o : _root_.String}
    {args : List Expr} (ho : (o, args.length) ∈ preOps) (hargs : M.denArgs ρ' args = args.map fun a => .exp (M.den ρ' a))
    (m : Moment U) : M.den ρ' (.op o args) m = M.preludeOp o (args.map (M.den ρ' · m)) := by
  obtain ⟨ps, ρ₀, d, hl, hd⟩ := preludeScope_pre (M := M) ho
  obtain ⟨-, l2⟩ := hr.lookup_prelude (pre_reserved _ ho) (pre_ne_self ho)
  rw [den, l2, hl]; simp only
  rw [hargs, show args.map (fun a => Arg.exp (M.den ρ' a)) = (args.map (M.den ρ')).map .exp by
    simp [List.map_map], hd _ m (by simp)]
  simp [List.map_map]; rfl

section
omit h
variable {w : World} (hw : w.defs = Δ)
include hw

theorem const_set_args {k n : _root_.Nat} {N O R ρ ρ' o args} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {m₁ m₂ : Moment U}
    (ho : o ∈ setOps) (hk : (tie Oracle.exec w k).constLevel (n + 1) ρ (.op o args) = true)
    (ha : ∀ a ∈ args, (tie Oracle.exec w k).constLevel n ρ a = true → M.den ρ' a m₁ = M.den ρ' a m₂) :
    M.den ρ' (.op o args) m₁ = M.den ρ' (.op o args) m₂ := by
  have ⟨l1, l2⟩ := hr.lookup_op (setOp_reserved o ho).1 (setOp_reserved o ho).2 (setOp_ne_self ho)
  have hst : Ctx.strictOps.contains o = true := by
    simp only [setOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [Ctx.constLevel, lookup_eq, hw, l1, hst, Bool.or_true, Bool.true_and, List.all_eq_true] at hk
  rw [den_setOp ho l2, den_setOp ho l2]
  congr 1
  exact List.map_congr_left fun a ha' => ha a ha' (hk a ha')

/-- A function of the fragment ref finds of constant level is one `Core` gives: a definition kept
unevaluated, or `EXCEPT`ed, is of no constant level. -/
theorem FcnE.core_of_const {k n : _root_.Nat} {N O R ρ ρ' e} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cf : FcnE θ O R e)
    (hk : (tie Oracle.exec w k).constLevel n ρ e = true) : Core θ O R e := by
  cases cf with
  | core c => exact c
  | except _ _ _ _ _ => cases n <;> simp [Ctx.constLevel] at hk
  | lit _ _ _ _ _ _ => cases n <;> simp [Ctx.constLevel] at hk
  | @name _ _ f hO hR hc =>
    exfalso
    rcases hr.fcn_def hO hR hc with ⟨ps, d, ρ₀, hps, h1⟩ | ⟨_, _, y, s, e, ρ₀, _, h1, -⟩
    · cases ps with
      | nil => exact hps rfl
      | cons => cases n <;> simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
    · rcases n with _ | _ | n <;> simp [Ctx.constLevel, lookup_eq, hw, h1] at hk

set_option maxHeartbeats 400000 in
mutual
/-- An expression ref finds of constant level means the same at every
moment. -/
theorem const_den {k : _root_.Nat} (n : _root_.Nat) {N O R ρ ρ' e} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (ce : Core θ O R e)
    (hk : (tie Oracle.exec w k).constLevel n ρ e = true) (m₁ m₂ : Moment U) : M.den ρ' e m₁ = M.den ρ' e m₂ := by
  match n, hk with
  | 0, hk => simp [Ctx.constLevel] at hk
  | n + 1, hk =>
    cases ce with
    | bool => rfl
    | int => rfl
    | str => rfl
    | @name _ _ x hxr hx hxO hxR =>
      rcases hr.lookup hxr with ⟨h1, h2, -⟩ | ⟨v, u, h1, h2, -⟩ | ⟨O₀, R₀, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ |
        ⟨_, _, _, _, -, -, -, hx'⟩ | ⟨_, _, _, _, _, -, -, -, -, hx', -⟩ | ⟨_, _, _, -, -, -, -, -, hx', -⟩ |
        ⟨_, _, _, _, _, _, _, _, -, -, -, -, hx', -⟩ | ⟨_, _, -, -, hJ⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, hx9⟩
      rotate_left 6
      · exact absurd hx' hxO
      · exact absurd hJ hxR
      · exact absurd hx9 hxR
      · simp only [Ctx.constLevel, lookup_eq, hw, h1] at hk
        rw [den, h2]; simp only
        unfold free; split <;> first | rfl | (simp at hk; rcases hk.2 with rfl | rfl | rfl | rfl <;> simp_all)
      · rw [den, h2]
      · simp only [Ctx.constLevel, lookup_eq, hw, h1] at hk
        rw [den, h2]; exact const_den n r0 cd hk m₁ m₂
      · exact absurd hx' hxO
      · exact absurd hx' hxO
      · exact absurd hx' hxO
    | @op _ _ o args ho hargs =>
      have ⟨l1, l2⟩ := hr.lookup_core ho
      simp only [Ctx.constLevel, lookup_eq, hw, l1, Bool.and_eq_true, List.all_eq_true] at hk
      rw [den_coreOp ho l2, den_coreOp ho l2]
      congr 1
      exact List.map_congr_left fun a ha => const_den n hr (hargs a ha) (hk.2 a ha) m₁ m₂
    | @call _ _ o args ho hargs hsets hnames hlam1 hlam2 hka hoR hos hna =>
      rcases hr.lookup (hr.ops o ho) with ⟨-, -, hn⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
        ⟨ps, d, ρ₀, G, h1, h2, hb, -⟩ | ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ |
        ⟨_, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, -, -, hJ⟩ | ⟨_, _, _, _, _, _, _, h1, -⟩
      rotate_left 4
      · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
      · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
      · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
      · exact absurd hJ hoR
      · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
      · exact absurd ho hn
      · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
      · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
      · simp only [Ctx.constLevel, lookup_eq, hw, h1, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
        obtain ⟨_, _, _, cd, r1, e⟩ := hr.callBound (O' := Oracle.exec) (n := k) hw ⟨hargs, hsets, hnames⟩ ⟨hlam1, hlam2⟩ hka hna h2 hb hk.1.1.1
        rcases e with e | ⟨-, hc, -⟩
        · rw [e]
          exact const_den n r1 (cd.core hos) hk.1.2 m₁ m₂
        · -- a call of a recursive operator's body names a looping operator
          obtain ⟨y, -, hcy, hy⟩ := hc
          obtain ⟨z, hz, hl⟩ := loops?_of_cyclic hy hcy
          have hk2 := hk.2
          rw [tie_w, hw] at hk2
          simp only [Bool.not_eq_true', List.any_eq_false] at hk2
          exact absurd hl (by simpa using hk2 z hz)
    | prime =>
      obtain ⟨l1, -⟩ := hr.lookup_op (show "'" ∈ reserved by simp [reserved]) (by decide) (by decide)
      simp [Ctx.constLevel, lookup_eq, hw, l1, Ctx.strictOps] at hk
    | unchanged =>
      obtain ⟨l1, -⟩ := hr.lookup_op (show "UNCHANGED" ∈ reserved by simp [reserved]) (by decide) (by decide)
      simp [Ctx.constLevel, lookup_eq, hw, l1, Ctx.strictOps] at hk
    | enabled =>
      obtain ⟨l1, -⟩ := hr.lookup_op (show "ENABLED" ∈ reserved by simp [reserved]) (by decide) (by decide)
      simp [Ctx.constLevel, lookup_eq, hw, l1, Ctx.strictOps] at hk
    | cdot | cdotU =>
      obtain ⟨l1, -⟩ := hr.lookup_op (show "\\cdot" ∈ reserved by simp [reserved]) (by decide) (by decide)
      simp [Ctx.constLevel, lookup_eq, hw, l1, Ctx.strictOps] at hk
    | boxAct | boxSet =>
      obtain ⟨l1, -⟩ := hr.lookup_op (show "[A]_" ∈ reserved by simp [reserved]) (by decide) (by decide)
      simp [Ctx.constLevel, lookup_eq, hw, l1, Ctx.strictOps] at hk
    | angleAct | angleSet =>
      obtain ⟨l1, -⟩ := hr.lookup_op (show "<<A>>_" ∈ reserved by simp [reserved]) (by decide) (by decide)
      simp [Ctx.constLevel, lookup_eq, hw, l1, Ctx.strictOps] at hk
    | @memSet _ _ o a S ho' ca cs =>
      have ho : o ∈ coreOps := by rcases ho' with rfl | rfl <;> simp [coreOps]
      have ⟨l1, l2⟩ := hr.lookup_core ho
      simp only [Ctx.constLevel, lookup_eq, hw, l1, Bool.and_eq_true, List.all_eq_true] at hk
      rw [den_coreOp ho l2, den_coreOp ho l2]
      simp only [List.map_cons, List.map_nil]
      rw [const_den n hr ca (hk.2 a (by simp)) m₁ m₂, const_den_set n hr cs (hk.2 S (by simp)) m₁ m₂]
    | @subSet _ _ a S ca cs =>
      have ⟨l1, l2⟩ := hr.lookup_core (show "\\subseteq" ∈ coreOps by decide)
      simp only [Ctx.constLevel, lookup_eq, hw, l1, Bool.and_eq_true, List.all_eq_true] at hk
      rw [den_coreOp (by decide) l2, den_coreOp (by decide) l2]
      simp only [List.map_cons, List.map_nil]
      rw [const_den_set n hr ca (hk.2 a (by simp)) m₁ m₂, const_den_set n hr cs (hk.2 S (by simp)) m₁ m₂]
    | @eqSet _ _ o a b ho' ca cb =>
      have ho : o ∈ coreOps := by rcases ho' with rfl | rfl <;> simp [coreOps]
      have ⟨l1, l2⟩ := hr.lookup_core ho
      simp only [Ctx.constLevel, lookup_eq, hw, l1, Bool.and_eq_true, List.all_eq_true] at hk
      rw [den_coreOp ho l2, den_coreOp ho l2]
      simp only [List.map_cons, List.map_nil]
      rw [const_den_set n hr ca (hk.2 a (by simp)) m₁ m₂, const_den_set n hr cb (hk.2 b (by simp)) m₁ m₂]
    | @pre _ _ o args ho hargs =>
      obtain ⟨l1, -⟩ := hr.lookup_prelude (pre_reserved _ ho) (pre_ne_self ho)
      rw [den_pre hr ho (denArgs_exp hr hargs), den_pre hr ho (denArgs_exp hr hargs)]
      have hst : Ctx.strictOps.contains o = true := by
        simp only [preOps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ho
        rcases ho with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
      simp only [Ctx.constLevel, lookup_eq, hw, l1, hst, Bool.and_eq_true, List.all_eq_true] at hk
      congr 1
      exact List.map_congr_left fun a ha => const_den n hr (hargs a ha) (hk.2 a ha) m₁ m₂
    | @preSet _ _ o a ho cs =>
      have ho1 : (o, [a].length) ∈ preOps := by rw [List.length_singleton]; rcases ho with rfl | rfl | rfl <;> decide
      obtain ⟨l1, -⟩ := hr.lookup_prelude (pre_reserved _ ho1) (pre_ne_self ho1)
      have hst : Ctx.strictOps.contains o = true := by rcases ho with rfl | rfl | rfl <;> decide
      simp only [Ctx.constLevel, lookup_eq, hw, l1, hst, Bool.and_eq_true, List.all_eq_true] at hk
      have hka := hk.2 a (by simp)
      have hd := cs.denArgs hr fun g hg ps d ρ₀ h1 => by
        subst hg
        cases ps with
        | nil => rfl
        | cons =>
          cases n with
          | zero => simp [Ctx.constLevel] at hka
          | succ n' => simp [Ctx.constLevel, lookup_eq, hw, h1] at hka
      rw [den_pre hr ho1 hd, den_pre hr ho1 hd]
      simp only [List.map_cons, List.map_nil]
      rw [const_den_set n hr cs hka m₁ m₂]
    | @appSelf _ _ f a hfO hfR hfc ca =>
      have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
      simp only [Ctx.constLevel, lookup_eq, hw, l1, Bool.and_eq_true, List.all_eq_true] at hk
      rw [den_coreOp (by decide) l2, den_coreOp (by decide) l2]
      simp only [List.map_cons, List.map_nil]
      rw [const_den n hr ca (hk.2 a (by simp)) m₁ m₂]
      rcases hr.lookup (hr.ops f hfO) with ⟨-, -, hn⟩ | ⟨_, _, -, -, -, hR⟩ | ⟨_, _, _, _, _, -, -, -, -, hR⟩ |
        ⟨_, _, _, _, -, h2, -⟩ | ⟨_, _, _, _, _, -, -, -, -, -, hR⟩ | ⟨_, _, _, -, -, -, h2, -⟩ |
        ⟨_, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, -, hJ, -⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, hfc', -, -⟩
      rotate_left 7
      · obtain ⟨ps, hps, h1⟩ := hJ hfO
        have := hk.2 (.name f) (by simp)
        cases ps with
        | nil => exact absurd rfl hps
        | cons =>
          cases n with
          | zero => simp [Ctx.constLevel] at this
          | succ n' => simp [Ctx.constLevel, lookup_eq, hw, h1] at this
      · rw [hfc] at hfc'; cases hfc'
      · exact absurd hfO hn
      · exact absurd hfR hR
      · exact absurd hfR hR
      · rw [den, h2]
      · exact absurd hfR hR
      · rw [den, h2]
      · exfalso
        have := hk.2 (.name f) (by simp)
        cases n with
        | zero => simp [Ctx.constLevel] at this
        | succ n' =>
          simp only [Ctx.constLevel, lookup_eq, hw, h1] at this
          cases n' <;> simp [Ctx.constLevel, natRec] at this
    | @appFcn _ _ f a cf ca =>
      have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
      simp only [Ctx.constLevel, lookup_eq, hw, l1, Bool.and_eq_true, List.all_eq_true] at hk
      rw [den_coreOp (by decide) l2, den_coreOp (by decide) l2]
      simp only [List.map_cons, List.map_nil]
      rw [const_den n hr (cf.core_of_const hw hr (hk.2 f (by simp))) (hk.2 f (by simp)) m₁ m₂,
        const_den n hr ca (hk.2 a (by simp)) m₁ m₂]
    | @eqFcn _ _ o a b ho' cf cg =>
      have ho : o ∈ coreOps := by rcases ho' with rfl | rfl <;> simp [coreOps]
      have ⟨l1, l2⟩ := hr.lookup_core ho
      simp only [Ctx.constLevel, lookup_eq, hw, l1, Bool.and_eq_true, List.all_eq_true] at hk
      rw [den_coreOp ho l2, den_coreOp ho l2]
      simp only [List.map_cons, List.map_nil]
      rw [const_den n hr (cf.core_of_const hw hr (hk.2 a (by simp))) (hk.2 a (by simp)) m₁ m₂,
        const_den n hr (cg.core_of_const hw hr (hk.2 b (by simp))) (hk.2 b (by simp)) m₁ m₂]
    | @eqPart _ _ o a b ho' cp cq =>
      have ho : o ∈ coreOps := by rcases ho' with rfl | rfl <;> simp [coreOps]
      have ⟨l1, l2⟩ := hr.lookup_core ho
      simp only [Ctx.constLevel, lookup_eq, hw, l1, Bool.and_eq_true, List.all_eq_true] at hk
      rw [den_coreOp ho l2, den_coreOp ho l2]
      simp only [List.map_cons, List.map_nil]
      rw [const_den_partL n hr cp (hk.2 a (by simp)) m₁ m₂, const_den_partL n hr cq (hk.2 b (by simp)) m₁ m₂]
    | @memPart _ _ o a S ho' cp cs =>
      have ho : o ∈ coreOps := by rcases ho' with rfl | rfl <;> simp [coreOps]
      have ⟨l1, l2⟩ := hr.lookup_core ho
      simp only [Ctx.constLevel, lookup_eq, hw, l1, Bool.and_eq_true, List.all_eq_true] at hk
      rw [den_coreOp ho l2, den_coreOp ho l2]
      simp only [List.map_cons, List.map_nil]
      rw [const_den_part n hr cp (hk.2 a (by simp)) m₁ m₂, const_den_partMem n hr cs (hk.2 S (by simp)) m₁ m₂]
    | @eqSets _ _ o a b ho' ca cb =>
      have ho : o ∈ coreOps := by rcases ho' with rfl | rfl <;> simp [coreOps]
      have ⟨l1, l2⟩ := hr.lookup_core ho
      simp only [Ctx.constLevel, lookup_eq, hw, l1, Bool.and_eq_true, List.all_eq_true] at hk
      rw [den_coreOp ho l2, den_coreOp ho l2]
      simp only [List.map_cons, List.map_nil]
      rw [const_den_sets n hr ca (hk.2 a (by simp)) m₁ m₂, const_den_sets n hr cb (hk.2 b (by simp)) m₁ m₂]
    | appMap =>
      obtain ⟨l1, -⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
      cases n <;> simp [Ctx.constLevel, lookup_eq, hw, l1] at hk
    | _ => simp [Ctx.constLevel] at hk
termination_by (n, 0)

/-- So does a set of set expressions. -/
theorem const_den_sets {k : _root_.Nat} (n : _root_.Nat) {N O R ρ ρ' e} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cs : SetsE θ O R e)
    (hk : (tie Oracle.exec w k).constLevel n ρ e = true) (m₁ m₂ : Moment U) : M.den ρ' e m₁ = M.den ρ' e m₂ := by
  cases n with
  | zero => cases cs <;> simp [Ctx.constLevel] at hk
  | succ n' =>
    cases cs with
    | lit cbs =>
      exact const_set_args hw hr (show "{}" ∈ setOps by decide) hk fun d hd hd'' => const_den_set n' hr (cbs d hd) hd'' m₁ m₂
    | map _ _ _ _ => simp [Ctx.constLevel] at hk
termination_by (n, 7)

/-- So does a tuple, a record or a function of set expressions. -/
theorem const_den_part {k : _root_.Nat} (n : _root_.Nat) {N O R ρ ρ' e} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cp : PartE θ O R e)
    (hk : (tie Oracle.exec w k).constLevel n ρ e = true) (m₁ m₂ : Moment U) : M.den ρ' e m₁ = M.den ρ' e m₂ := by
  cases cp with
  | @tuple _ _ bs cbs =>
    have ⟨t1, t2⟩ := hr.lookup_core (show "<<>>" ∈ coreOps by decide)
    cases n with
    | zero => simp [Ctx.constLevel] at hk
    | succ n' =>
      simp only [Ctx.constLevel, lookup_eq, hw, t1, Bool.and_eq_true, List.all_eq_true] at hk
      rw [den_coreOp (by decide) t2, den_coreOp (by decide) t2]
      congr 1
      exact List.map_congr_left fun b hb => const_den_set n' hr (cbs b hb) (hk.2 b hb) m₁ m₂
  | record _ | fcn _ _ _ _ | except _ _ _ _ | exceptAt _ _ | letOp _ _ _ _ _ _ _ _ _ _ => cases n <;> simp [Ctx.constLevel] at hk
termination_by (n, 2)

/-- So does one kept unevaluated too. -/
theorem const_den_partL {k : _root_.Nat} (n : _root_.Nat) {N O R ρ ρ' e} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cp : PartL θ O R e)
    (hk : (tie Oracle.exec w k).constLevel n ρ e = true) (m₁ m₂ : Moment U) : M.den ρ' e m₁ = M.den ρ' e m₂ := by
  cases cp with
  | part cp => exact const_den_part n hr cp hk m₁ m₂
  | fcn _ _ _ _ => cases n <;> simp [Ctx.constLevel] at hk
termination_by (n, 3)

/-- So does a set of them. -/
theorem const_den_partSet {k : _root_.Nat} (n : _root_.Nat) {N O R ρ ρ' e} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cs : PartSetE θ O R e)
    (hk : (tie Oracle.exec w k).constLevel n ρ e = true) (m₁ m₂ : Moment U) : M.den ρ' e m₁ = M.den ρ' e m₂ := by
  cases n with
  | zero => cases cs <;> simp [Ctx.constLevel] at hk
  | succ n' =>
    cases cs with
    | enum cbs =>
      exact const_set_args hw hr (show "{}" ∈ setOps by decide) hk fun d hd hd'' => const_den_part n' hr (cbs d hd) hd'' m₁ m₂
    | cup ca cb =>
      refine const_set_args hw hr (show "\\cup" ∈ setOps by decide) hk fun d hd hd'' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact const_den_partSet n' hr ca hd'' m₁ m₂
      · exact const_den_partSet n' hr cb hd'' m₁ m₂
    | cap ca cb =>
      refine const_set_args hw hr (show "\\cap" ∈ setOps by decide) hk fun d hd hd'' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact const_den_partSet n' hr ca hd'' m₁ m₂
      · exact const_den_partSet n' hr cb hd'' m₁ m₂
    | minus ca cb =>
      refine const_set_args hw hr (show "\\" ∈ setOps by decide) hk fun d hd hd'' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact const_den_partSet n' hr ca hd'' m₁ m₂
      · exact const_den_partSet n' hr cb hd'' m₁ m₂
termination_by (n, 4)

/-- So does a set of functions kept unevaluated. -/
theorem const_den_partFun {k : _root_.Nat} (n : _root_.Nat) {N O R ρ ρ' e} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cs : PartFunE θ O R e)
    (hk : (tie Oracle.exec w k).constLevel n ρ e = true) (m₁ m₂ : Moment U) : M.den ρ' e m₁ = M.den ρ' e m₂ := by
  cases cs with
  | funCore ca cb =>
    cases n with
    | zero => simp [Ctx.constLevel] at hk
    | succ n' =>
      refine const_set_args hw hr (show "->" ∈ setOps by decide) hk fun d hd hd'' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact const_den_set n' hr ca hd'' m₁ m₂
      · exact const_den n' hr cb hd'' m₁ m₂
  | funSubset ca ct =>
    cases n with
    | zero => simp [Ctx.constLevel] at hk
    | succ n' =>
      refine const_set_args hw hr (show "->" ∈ setOps by decide) hk fun d hd hd'' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact const_den_set n' hr ca hd'' m₁ m₂
      · exact const_den_set n' hr (.subset ct) hd'' m₁ m₂
  | seqCore cb =>
    cases n with
    | zero => simp [Ctx.constLevel] at hk
    | succ n' =>
      refine const_set_args hw hr (show "Seq" ∈ setOps by decide) hk fun d hd hd'' => ?_
      simp only [List.mem_singleton] at hd
      subst hd; exact const_den n' hr cb hd'' m₁ m₂
  | seqSubset ct =>
    cases n with
    | zero => simp [Ctx.constLevel] at hk
    | succ n' =>
      refine const_set_args hw hr (show "Seq" ∈ setOps by decide) hk fun d hd hd'' => ?_
      simp only [List.mem_singleton] at hd
      subst hd; exact const_den_set n' hr (.subset ct) hd'' m₁ m₂
termination_by (n, 5)

/-- So does a set of them, or a set of functions kept unevaluated. -/
theorem const_den_partMem {k : _root_.Nat} (n : _root_.Nat) {N O R ρ ρ' e} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cs : PartMemE θ O R e)
    (hk : (tie Oracle.exec w k).constLevel n ρ e = true) (m₁ m₂ : Moment U) : M.den ρ' e m₁ = M.den ρ' e m₂ := by
  cases cs with
  | sets cs => exact const_den_partSet n hr cs hk m₁ m₂
  | «fun» cs => exact const_den_partFun n hr cs hk m₁ m₂
  | capFun ca cb =>
    cases n with
    | zero => simp [Ctx.constLevel] at hk
    | succ n' =>
      refine const_set_args hw hr (show "\\cap" ∈ setOps by decide) hk fun d hd hd'' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact const_den_partSet n' hr ca hd'' m₁ m₂
      · exact const_den_partFun n' hr cb hd'' m₁ m₂
  | minusFun ca cb =>
    cases n with
    | zero => simp [Ctx.constLevel] at hk
    | succ n' =>
      refine const_set_args hw hr (show "\\" ∈ setOps by decide) hk fun d hd hd'' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact const_den_partSet n' hr ca hd'' m₁ m₂
      · exact const_den_partFun n' hr cb hd'' m₁ m₂
termination_by (n, 6)

/-- So does a set expression. -/
theorem const_den_set {k : _root_.Nat} (n : _root_.Nat) {N O R ρ ρ' S} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (cs : SetE θ O R S) (hk : (tie Oracle.exec w k).constLevel n ρ S = true) (m₁ m₂ : Moment U) : M.den ρ' S m₁ = M.den ρ' S m₂ := by
  match n, hk, cs with
  | n, hk, .core ce => exact const_den n hr ce hk m₁ m₂
  | 0, hk, _ => simp [Ctx.constLevel] at hk
  | n + 1, hk, .name hxr hx' hxR =>
    rcases hr.lookup hxr with ⟨h1, h2, -⟩ | ⟨v, u, h1, h2, -⟩ | ⟨O₀, R₀, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ |
      ⟨ps, _, _, _, h1, -, ⟨_, _, _, _, _, hps, -⟩, -⟩ | ⟨O₀, R₀, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ | ⟨_, _, _, -, -, -, -, -, -, hR⟩ |
      ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, hR⟩ | ⟨_, _, -, -, hR⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, hR⟩
    rotate_left 7
    · exact absurd hR hxR
    · exact absurd hR hxR
    · simp only [Ctx.constLevel, lookup_eq, hw, h1] at hk
      rw [den, h2]; simp only
      unfold free; split <;> first | rfl | (simp at hk; rcases hk.2 with rfl | rfl | rfl | rfl <;> simp_all)
    · rw [den, h2]
    · simp only [Ctx.constLevel, lookup_eq, hw, h1] at hk
      rw [den, h2]; exact const_den n r0 cd hk m₁ m₂
    · cases ps with
      | nil => exact absurd rfl hps
      | cons => simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
    · simp only [Ctx.constLevel, lookup_eq, hw, h1] at hk
      rw [den, h2]; exact const_den_set n r0 cd hk m₁ m₂
    · exact absurd hR.1 hxR
    · exact absurd hR hxR
  | n + 1, _, .nat =>
    rw [den, (hr.lookup_op (show "Nat" ∈ reserved by simp [reserved]) (by decide) (by decide)).2]; rfl
  | n + 1, _, .int =>
    rw [den, (hr.lookup_op (show "Int" ∈ reserved by simp [reserved]) (by decide) (by decide)).2]; rfl
  | n + 1, _, .string =>
    rw [den, (hr.lookup_op (show "STRING" ∈ reserved by simp [reserved]) (by decide) (by decide)).2]; rfl
  | n + 1, hk, .recordSet _ => simp [Ctx.constLevel] at hk
  | n + 1, hk, .domMap .. =>
    obtain ⟨l1, -⟩ := hr.lookup_core (show "DOMAIN" ∈ coreOps by decide)
    cases n <;> simp [Ctx.constLevel, lookup_eq, hw, l1] at hk
  | n + 1, hk, .domFcn cf =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "DOMAIN" ∈ coreOps by decide)
    simp only [Ctx.constLevel, lookup_eq, hw, l1, Bool.and_eq_true, List.all_eq_true] at hk
    rw [den_coreOp (by decide) l2, den_coreOp (by decide) l2]
    simp only [List.map_cons, List.map_nil]
    rw [const_den n hr (cf.core_of_const hw hr (hk.2 _ (by simp))) (hk.2 _ (by simp)) m₁ m₂]
  | n + 1, hk, .mapApp .. =>
    obtain ⟨l1, -⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    cases n <;> simp [Ctx.constLevel, lookup_eq, hw, l1] at hk
  | n + 1, hk, .recApp .. =>
    obtain ⟨l1, -⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    cases n <;> simp [Ctx.constLevel, lookup_eq, hw, l1] at hk
  | n + 1, hk, .exceptApp .. | n + 1, hk, .exceptAtApp .. =>
    obtain ⟨l1, -⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    cases n <;> simp [Ctx.constLevel, lookup_eq, hw, l1] at hk
  | n + 1, hk, .tupleApp cbs ca =>
    rename_i bs a
    have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    have ⟨t1, t2⟩ := hr.lookup_core (show "<<>>" ∈ coreOps by decide)
    simp only [Ctx.constLevel, lookup_eq, hw, l1, Bool.and_eq_true, List.all_eq_true] at hk
    rw [den_coreOp (by decide) l2, den_coreOp (by decide) l2]
    simp only [List.map_cons, List.map_nil]
    rw [const_den n hr ca (hk.2 _ (by simp)) m₁ m₂]
    have h1 := hk.2 (.op "<<>>" bs) (by simp)
    cases n with
    | zero => simp [Ctx.constLevel] at h1
    | succ n' =>
      simp only [Ctx.constLevel, lookup_eq, hw, t1, Bool.and_eq_true, List.all_eq_true] at h1
      rw [den_coreOp (by decide) t2, den_coreOp (by decide) t2]
      congr 3
      exact List.map_congr_left fun b hb => const_den_set n' hr (cbs b hb) (h1.2 b hb) m₁ m₂
  | n + 1, hk, @SetE.subset _ _ _ _ ca =>
    refine const_set_args hw hr (show "SUBSET" ∈ setOps by decide) hk fun b hb hb' => ?_
    simp only [List.mem_singleton] at hb; subst hb; exact const_den_set n hr ca hb' m₁ m₂
  | n + 1, hk, @SetE.seq _ _ _ _ ca =>
    refine const_set_args hw hr (show "Seq" ∈ setOps by decide) hk fun b hb hb' => ?_
    simp only [List.mem_singleton] at hb; subst hb; exact const_den_set n hr ca hb' m₁ m₂
  | n + 1, hk, @SetE.funSet _ _ _ _ _ ca cb =>
    refine const_set_args hw hr (show "->" ∈ setOps by decide) hk fun d hd hd' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact const_den_set n hr ca hd' m₁ m₂
    · exact const_den_set n hr cb hd' m₁ m₂
  | n + 1, hk, @SetE.product _ _ _ _ cargs =>
    exact const_set_args hw hr (show "\\X" ∈ setOps by decide) hk fun d hd hd' =>
      const_den_set n hr (cargs d hd) hd' m₁ m₂
  | n + 1, hk, .setBin ho ca cb =>
    refine const_set_args hw hr (setBin_setOps ho) hk fun d hd hd' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact const_den_set n hr ca hd' m₁ m₂
    · exact const_den_set n hr cb hd' m₁ m₂
  | n + 1, hk, .ite cp ca cb =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "IF" ∈ coreOps by decide)
    simp only [Ctx.constLevel, lookup_eq, hw, l1, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      Bool.or_eq_true, beq_iff_eq, true_or, true_and] at hk
    obtain ⟨hp, ha, hb⟩ := hk
    rw [den_coreOp (show "IF" ∈ coreOps by decide) l2, den_coreOp (show "IF" ∈ coreOps by decide) l2]
    simp only [List.map_cons, List.map_nil, const_den n hr cp hp m₁ m₂, const_den_set n hr ca ha m₁ m₂,
      const_den_set n hr cb hb m₁ m₂]
  | n + 1, hk, .filter .. | n + 1, hk, .case .. => simp [Ctx.constLevel] at hk
  | n + 1, hk, .letIn .. | n + 1, hk, .letSet .. | n + 1, hk, .letOp .. => simp [Ctx.constLevel] at hk
  | n + 1, hk, .prime _ =>
    obtain ⟨l1, -⟩ := hr.lookup_op (show "'" ∈ reserved by simp [reserved]) (by decide) (by decide)
    simp [Ctx.constLevel, lookup_eq, hw, l1, Ctx.strictOps] at hk
  | n + 1, hk, .unionMap .. =>
    refine const_set_args hw hr (show "UNION" ∈ setOps by decide) hk fun d hd hd' => ?_
    simp only [List.mem_singleton] at hd; subst hd; cases n <;> simp [Ctx.constLevel] at hd'
  | n + 1, hk, .unionEnum cbs =>
    refine const_set_args hw hr (show "UNION" ∈ setOps by decide) hk fun d hd hd' => ?_
    simp only [List.mem_singleton] at hd; subst hd
    match n, hd' with
    | 0, hd' => simp [Ctx.constLevel] at hd'
    | n + 1, hd' => exact const_set_args hw hr (show "{}" ∈ setOps by decide) hd' fun d hd hd'' =>
        const_den_set n hr (cbs d hd) hd'' m₁ m₂
  | n + 1, hk, .unionSet ca =>
    refine const_set_args hw hr (show "UNION" ∈ setOps by decide) hk fun d hd hd' => ?_
    simp only [List.mem_singleton] at hd; subst hd; exact const_den_set n hr ca hd' m₁ m₂
  | n + 1, hk, .call ho hargs hsets hnames hlam1 hlam2 hka hoR hna =>
    rcases hr.lookup (hr.ops _ ho) with ⟨-, -, hn⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
      ⟨ps, d, ρ₀, G, h1, h2, hb, -⟩ | ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ |
      ⟨_, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, -, -, hJ⟩ | ⟨_, _, _, _, _, _, _, h1, -⟩
    rotate_left 4
    · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
    · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
    · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
    · exact absurd hJ hoR
    · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
    · exact absurd ho hn
    · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
    · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
    · simp only [Ctx.constLevel, lookup_eq, hw, h1, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
      obtain ⟨_, _, _, cd, r1, e⟩ := hr.callBound (O' := Oracle.exec) (n := k) hw ⟨hargs, hsets, hnames⟩ ⟨hlam1, hlam2⟩ hka hna h2 hb hk.1.1.1
      rcases e with e | ⟨-, hc, -⟩
      · rw [e]
        exact const_den_set n r1 cd.setE hk.1.2 m₁ m₂
      · obtain ⟨y, -, hcy, hy⟩ := hc
        obtain ⟨z, hz, hl⟩ := loops?_of_cyclic hy hcy
        have hk2 := hk.2
        rw [tie_w, hw] at hk2
        simp only [Bool.not_eq_true', List.any_eq_false] at hk2
        exact absurd hl (by simpa using hk2 z hz)
termination_by (n, 1)
end

end

section
variable {w : World} (hι : M.Fresh ι) (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars)
include hι hw hv


omit hw hv in
theorem pre_rep {n : _root_.Nat} {o : _root_.String} {vs : List Val} {v : Val} (ho : (o, vs.length) ∈ preOps)
    (hvs : ∀ v ∈ vs, Ground v ∧ M.Wf ι v) (e : (tie Oracle.exec w n).strict o vs = .ok v) :
    Rep M ι v (M.preludeOp o (vs.map (M.ofVal ι))) := by
  have rep : ∀ v ∈ vs, Rep M ι v (M.ofVal ι v) := fun v hv => ⟨(hvs v hv).1, (hvs v hv).2, rfl⟩
  simp only [preOps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ho
  rcases ho with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  all_goals rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨f, rest⟩⟩⟩⟩ <;> simp at h1
  · have e' : (tie Oracle.exec w n).app a (.int 1) = .ok v := by rw [← e]; unfold Ctx.strict Ctx.strict1; rfl
    have := app_rep h hι (rep a (.head _)) ⟨.int 1, by rw [Wf] <;> simp, rfl⟩ e'
    rwa [ofVal_int] at this
  · exact tail_rep h (rep a (.head _)) (by rw [← e]; unfold Ctx.strict; rfl)
  · exact concat_rep h (rep a (.head _)) (rep b (.tail _ (.head _))) (by rw [← e]; unfold Ctx.strict; rfl)
  · exact append_rep h (rep a (.head _)) (rep b (.tail _ (.head _))) (by rw [← e]; unfold Ctx.strict; rfl)
  · exact subseq_rep h hι rfl (rep a (.head _)) e
  · exact card_rep h hι (rep a (.head _)) e
  · exact pow_rep h (rep a (.head _)) (rep b (.tail _ (.head _))) e
  · exact isFinite_rep h (rep a (.head _)) e
  · unfold Ctx.strict Ctx.strict1 at e; cases e; exact rep_bool true
  · unfold Ctx.strict Ctx.strict1 at e; cases e; exact rep _ (.head _)
  · unfold Ctx.strict Ctx.strict2 at e; cases e; exact rep _ (.tail _ (.head _))
  · unfold Ctx.strict Ctx.strict2 at e
    obtain ⟨t, et, e⟩ := bind_ok e
    cases t
    · simp [undef, throw, throwThe, MonadExceptOf.throw] at e
    · cases e
      show Rep M ι (.bool true) (M.cond (M.eq _ M.TRUE) M.TRUE _)
      rw [asBool_rep true et, if_pos rfl, cond_pos (holds_eq.2 rfl)]
      exact rep_bool true

omit hw hv in
/-- `Cardinality(S)`, `IsFiniteSet(S)` and `PrintT(S)` of a set expression,
enumerated or not: of a set not enumerated, ref answers only that an
infinite one is not finite. -/
theorem preSet_rep {K k : _root_.Nat} {o : _root_.String}
    (ho : o = "Cardinality" ∨ o = "IsFiniteSet" ∨ o = "PrintT") {a r : Val} {A : U} (ra : SetRep M ι w K a A)
    (e : (tie Oracle.exec w k).strict o [a] = .ok r) : Rep M ι r (M.preludeOp o [A]) := by
  by_cases hp : o = "PrintT"
  · subst hp
    have e' : (tie Oracle.exec w k).strict1 "PrintT" a = .ok r := by rw [← e]; unfold Ctx.strict; rfl
    unfold Ctx.strict1 at e'; cases e'; exact rep_bool true
  replace ho : o = "Cardinality" ∨ o = "IsFiniteSet" := ho.imp_right (·.resolve_right hp)
  rcases ra with ra | ⟨⟨L, rfl⟩, -, -, hi⟩
  · rcases ho with rfl | rfl
    · exact card_rep h hι ra e
    · exact isFinite_rep h ra e
  rcases ho with rfl | rfl
  · have e' : (tie Oracle.exec w k).strict1 "Cardinality" (.lazy L) = .ok r := by rw [← e]; unfold Ctx.strict; rfl
    change (if L.infinite then _ else if (Val.lazy L).isSet then _ else _) = Except.ok r at e'
    split at e'
    · simp [undef, throw, throwThe, MonadExceptOf.throw] at e'
    split at e' <;> simp [Functor.map, Except.map, Oracle.exec, unknown, undef, throw, throwThe, MonadExceptOf.throw] at e'
  · have e' : (tie Oracle.exec w k).strict1 "IsFiniteSet" (.lazy L) = .ok r := by rw [← e]; unfold Ctx.strict; rfl
    change boolean (if L.infinite then _ else if (Val.lazy L).isSet then _ else _) = Except.ok r at e'
    split at e'
    · rename_i hL
      cases e'
      refine rep_of_holds (X := M.isFiniteOf A) (by unfold isFiniteOf bEx; exact isBool_Ex) ?_
      simp only [Bool.false_eq_true, iff_false]
      exact not_isFinite h (hi L rfl hL)
    split at e' <;> simp [Functor.map, Except.map, Oracle.exec, unknown, boolean, undef, throw, throwThe, MonadExceptOf.throw] at e'

omit hι hw hv in
theorem rep_canon {v : Val} {u : U} (r : Rep M ι v u) : Rep M ι v.canon u := by
  have ⟨w', e'⟩ := canon_sound h r.1 r.2.1
  exact ⟨ground_of_canon _ (canon_canon _) (ground_canon _ (ground_of_Ground r.1)), w', by rw [e', r.2.2]⟩

omit h hι in
/-- `f[x \in Nat] == e` ref keeps unevaluated, over `Nat`. -/
theorem natRec_eval {i N O R} {σ : St} {ρ₀ : Env} {ρ₀' : Scope U} (r0 : EnvRep M ι θ Δ w N O R ρ₀ ρ₀')
    {f y : _root_.String} {γ : NatGuard} {a b : Expr} {v : Val}
    (e : (tie Oracle.exec w i).eval σ ρ₀ (natRec f y γ a b) = .ok v) :
    v = .lazy (.fcn (.lazy .nat) y (.letIn f [] (.name "$self") (natIf y γ a b)) ρ₀ σ) := by
  unfold natRec at e
  simp only [Ctx.eval] at e
  obtain ⟨S, eS, e⟩ := bind_ok e
  obtain ⟨S₀, es, ef⟩ := bind_ok eS
  have hS₀ : S₀ = .lazy .nat := by
    match i, es with
    | 0, es => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at es
    | i' + 1, es =>
      change Val.canon <$> (tie Oracle.exec w i').eval σ ρ₀ (.name "Nat") = .ok S₀ at es
      obtain ⟨l1, -⟩ := r0.lookup_op (show "Nat" ∈ reserved by simp [reserved]) (by decide) (by decide)
      have hl : (tie Oracle.exec w i').lookup ρ₀ "Nat" = none := by rw [lookup_eq, hw, l1]
      simp only [Ctx.eval, hl, tie_w, show w.vars.contains "Nat" = false by simpa using hv "Nat" (by simp),
        Bool.false_eq_true, ↓reduceIte, Ctx.constant] at es
      cases es; unfold Val.canon; rfl
  subst hS₀
  cases ef
  unfold Ctx.binder at e
  simp only at e
  split at e
  · unfold Ctx.whole at e
    split at e
    · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e
    · simp [pure, Except.pure] at e; exact e.symm
  · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e

omit h hι hw hv in
theorem ev_canon {O n σ ρ e v} (ev : (tie O w n).ev σ ρ e = .ok v) : Canon v := by
  cases n with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
  | succ n =>
    change Val.canon <$> (tie O w n).eval σ ρ e = .ok v at ev
    rcases e1 : (tie O w n).eval σ ρ e with _ | v₀
    · rw [e1] at ev; cases ev
    rw [e1] at ev; cases ev; exact canon_canon _

omit h hι hw hv in
/-- Applying a function answers alike at every depth that answers. -/
theorem app_agree {k K : _root_.Nat} {a b r r' : Val} (h1 : (tie Oracle.exec w k).app a b = .ok r)
    (h2 : (tie Oracle.exec w K).app a b = .ok r') : r = r' := by
  have mono : ∀ {k K}, k ≤ K → Refines ((tie Oracle.exec w k).app a b) ((tie Oracle.exec w K).app a b) := by
    intro k K hk
    induction hk with
    | refl => exact Refines.refl
    | step _ ih => exact ih.trans ((tie_mono Oracle.exec w mono_exec _).app a b)
  rcases Nat.le_total k K with hk | hk
  · have := mono hk; rw [h1, h2] at this
    have e : Except.ok r' = Except.ok r := this
    exact (Except.ok.inj e).symm
  · have := mono hk; rw [h1, h2] at this
    have e : Except.ok r = Except.ok r' := this
    exact (Except.ok.inj e)

omit h hι hw hv in
/-- A function ref keeps unevaluated, applied: the body, where the
argument is in the domain. -/
theorem app_lazy_ok {j : _root_.Nat} {S : Val} {x : _root_.String} {e : Expr} {ρ : Env} {σ : St} {a r : Val}
    (ev : (tie Oracle.exec w (j + 1)).app (.lazy (.fcn S x e ρ σ)) a = .ok r) :
    (tie Oracle.exec w j).mem a S = .ok true ∧
    (tie Oracle.exec w j).ev σ ((x, .val a) :: ("$self", .val (.lazy (.fcn S x e ρ σ))) :: ρ) e = .ok r := by
  change (tie Oracle.exec w j).apply (.lazy (.fcn S x e ρ σ)) a = .ok r at ev
  unfold Ctx.apply at ev
  obtain ⟨b, eb, ev⟩ := bind_ok ev
  cases b
  · simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
  · exact ⟨eb, ev⟩

omit h hι hw hv in
/-- `[x \in S |-> e]` over a set ref keeps unevaluated: kept so too, at the
state it is made at. -/
theorem binder_fcn_lazy {j : _root_.Nat} {σ : St} {ρ : Env} {x : _root_.String} {L : Lazy} {body : Expr} {v : Val}
    (e : (tie Oracle.exec w j).binder σ ρ .fcn x (.lazy L) body = .ok v) : v = .lazy (.fcn (.lazy L) x body ρ σ) := by
  unfold Ctx.binder Ctx.whole at e
  cases L <;> simp only [Val.isSet, Bool.false_eq_true, ↓reduceIte] at e <;>
    repeat first | exact absurd e unknown_not_ok | (cases e; rfl) | split at e

omit hι hw hv in
/-- `[x \in S |-> e]` ref keeps unevaluated over `S`, applied to `a`: where
`S` has `a`, the body's value of it, the function's value there. The body
does not mention `$self`, which ref binds to the function as it applies it. -/
theorem map_app_rep {j N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (ihj : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
      (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    {x : _root_.String} {s body : Expr} (hx : x ∉ reserved) (hxR : x ∉ R) (cb : Core θ O R body)
    (hself : ¬ Mentions "$self" body) {S₀ : Val} (rS : MemRep M ι w j S₀ (M.den ρ' s m))
    {a r : Val} {A : U} (ra : Rep M ι a A)
    (e : (tie Oracle.exec w (j + 1)).app (.lazy (.fcn S₀ x body ρ σ)) a = .ok r) :
    Rep M ι r (M.fapply (M.den ρ' (.bind .fcn x s body) m) A) := by
  obtain ⟨em, eb⟩ := app_lazy_ok e
  have hm := (rS j (Nat.le_refl _) a true ra.1 ra.2.1 em).1 rfl
  rw [← ra.2.2] at hm
  have rb := ihj σ m hs _ _ body r (.val hx hxR ra (.self (F := M.default) hr)) cb eb
  have hd : M.den ((x, .exp fun _ => A) :: ("$self", .exp fun _ => M.default) :: ρ') body =
      M.den ((x, .exp fun _ => A) :: ρ') body := den_agree body fun y hy => by
    by_cases hyx : y = x
    · subst hyx; simp [List.lookup]
    · have hys : y ≠ "$self" := by rintro rfl; exact hself hy
      have h1 : (y == x) = false := by simpa using hyx
      have h2 : (y == "$self") = false := by simpa using hys
      simp only [List.lookup, h1, h2]
  rw [hd] at rb
  rw [den, holds_eq.1 (h.fapply _ _ _ hm)]
  exact rb

omit hι hw hv in
/-- `map_app_rep` of a body that is a set expression: its value stands for the set. -/
theorem map_app_setRep {j N K : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (ihj : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    {x : _root_.String} {s body : Expr} (hx : x ∉ reserved) (hxR : x ∉ R) (cb : SetE θ O R body)
    (hself : ¬ Mentions "$self" body) {S₀ : Val} (rS : MemRep M ι w j S₀ (M.den ρ' s m))
    {a r : Val} {A : U} (ra : Rep M ι a A)
    (e : (tie Oracle.exec w (j + 1)).app (.lazy (.fcn S₀ x body ρ σ)) a = .ok r) :
    SetRep M ι w K r (M.fapply (M.den ρ' (.bind .fcn x s body) m) A) := by
  obtain ⟨em, eb⟩ := app_lazy_ok e
  have hm := (rS j (Nat.le_refl _) a true ra.1 ra.2.1 em).1 rfl
  rw [← ra.2.2] at hm
  have rb := ihj σ m hs _ _ body r (.val hx hxR ra (.self (F := M.default) hr)) cb eb
  have hd : M.den ((x, .exp fun _ => A) :: ("$self", .exp fun _ => M.default) :: ρ') body =
      M.den ((x, .exp fun _ => A) :: ρ') body := den_agree body fun y hy => by
    by_cases hyx : y = x
    · subst hyx; simp [List.lookup]
    · have hys : y ≠ "$self" := by rintro rfl; exact hself hy
      have h1 : (y == x) = false := by simpa using hyx
      have h2 : (y == "$self") = false := by simpa using hys
      simp only [List.lookup, h1, h2]
  rw [hd] at rb
  rw [den, holds_eq.1 (h.fapply _ _ _ hm)]
  exact rb

section recfcn
variable {n N : _root_.Nat}
  (ihLow : ∀ j < n, ∀ N', j ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
    EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e → (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
  {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U}
  (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hN : n ≤ N) {x f : _root_.String} {b : Expr}
  (hx : x ∉ reserved) (hxR : x ∉ R) (hf : f ∉ reserved) (hfc : θ.fcns f = false) (hfl : θ.flat = false)
  (hcdu : θ.cdotU = false) (cb : Core θ (f :: O) (f :: R) b)
include ihLow hs hr hN hx hxR hf hfc hfl hcdu cb

omit hι hw hv in
/-- Where ref applies a recursive function it keeps unevaluated, it gives
the body's value of the argument, the function `F` there: for any `F`
that has, of what ref answers, its values. By induction on depth, as ref
applies the function within its body only deeper. -/
theorem recfcn_app {S : Val} (F : U)
    (hF : ∀ k a A r, Canon a → Rep M ι a A →
      (tie Oracle.exec w k).app (.lazy (.fcn S x (.letIn f [] (.name "$self") b) ρ σ)) a = .ok r →
      Rep M ι r (M.den ((x, .exp fun _ => A) :: ("$self", .exp fun _ => F) :: ρ') (.letIn f [] (.name "$self") b) m) →
      Rep M ι r (M.fapply F A)) :
    ∀ k ≤ n, ∀ a A r, Canon a → Rep M ι a A →
      (tie Oracle.exec w k).app (.lazy (.fcn S x (.letIn f [] (.name "$self") b) ρ σ)) a = .ok r →
      Rep M ι r (M.den ((x, .exp fun _ => A) :: ("$self", .exp fun _ => F) :: ρ') (.letIn f [] (.name "$self") b) m) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k IH =>
  intro hk a A r ca ra ev
  match k, IH, hk, ev with
  | 0, _, _, ev => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
  | j + 1, IH, hk, ev =>
    obtain ⟨-, ev⟩ := app_lazy_ok ev
    match j, IH, hk, ev with
    | 0, _, _, ev => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    | i + 1, IH, hk, ev =>
      change Val.canon <$> (tie Oracle.exec w i).eval σ _ (.letIn f [] (.name "$self") b) = .ok r at ev
      rcases e1 : (tie Oracle.exec w i).eval σ ((x, .val a) :: ("$self", .val (.lazy (.fcn S x
          (.letIn f [] (.name "$self") b) ρ σ))) :: ρ) (.letIn f [] (.name "$self") b) with _ | r₀
      · rw [e1] at ev; cases ev
      rw [e1] at ev; cases ev
      simp only [Ctx.eval, List.isEmpty_nil, ↓reduceIte] at e1
      apply rep_canon h
      have hsx : ("$self" == x) = false := by simp; rintro rfl; exact hx (by simp [reserved])
      rw [den]; simp only [List.isEmpty_nil, ↓reduceIte]
      have hd : M.den ((x, .exp fun _ => A) :: ("$self", .exp fun _ => F) :: ρ') (.name "$self") = fun _ => F := by
        simp [den, List.lookup, hsx]
      rw [hd]
      refine ihLow i (by omega) i (Nat.le_refl _) σ m hs _ _ b r₀ ?_ cb e1
      refine .fcn hf hfc hfl (by simp [List.lookup, hsx]) (by unfold Val.canon; rfl)
        (fun k' hk' a' A' r' ca' ra' ev' => hF k' a' A' r' ca' ra' ev' (IH k' (by omega) (by omega) a' A' r' ca' ra' ev'))
        hx hxR cb hs rfl hF (hr.mono (by omega)) ?_ hcdu
      exact .val hx hxR ra (.self (hr.mono (by omega)))

omit hw hv in
/-- `f[x \in S] == e` over a set ref enumerates: the function ref computes
is the one `CHOOSE` picks, as it satisfies the definition and every
function that does is it. -/
theorem recfcn_rep {l : List Val} (hl : ∀ u ∈ l, Ground u ∧ M.Wf ι u) (hcl : ∀ u ∈ l, Canon u) {v : Val}
    (ev : (tie Oracle.exec w n).force (.lazy (.fcn (.set l) x (.letIn f [] (.name "$self") b) ρ σ)) = .ok v) :
    Rep M ι v (M.Choice fun F => M.eq F (M.Fcn (M.ofVal ι (.set l)) fun u =>
      M.den ((x, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ') (.letIn f [] (.name "$self") b) m)) := by
  unfold Ctx.force at ev
  dsimp only at ev
  have app := recfcn_app h ihLow hs hr hN hx hxR hf hfc hfl hcdu cb (S := .set l)
  generalize hL : Val.lazy (.fcn (.set l) x (.letIn f [] (.name "$self") b) ρ σ) = L at ev app
  obtain ⟨g, eg, e⟩ := bind_ok ev
  obtain ⟨hgl, hgv⟩ := mapM_pair eg
  have hkl : ∀ p ∈ g, p.1 ∈ l := fun p hp => hgl ▸ List.mem_map_of_mem hp
  have hk : ∀ p ∈ g, Ground p.1 ∧ M.Wf ι p.1 := fun p hp => hl _ (hkl p hp)
  have happ : ∀ p ∈ g, (tie Oracle.exec w n).app L p.1 = .ok p.2 := fun p hp => soft_ok (hgv p hp)
  have e0 := e
  rw [mkFcn_eq] at e
  obtain ⟨g', eg', e⟩ := bind_ok (show (do let g' ← g.foldlM (fcnStep _) []; pure (Val.fcn g')) = .ok v from e)
  cases e
  obtain ⟨e', nd⟩ := fcn_fold h hι rfl g [] g' (fun p hp => hk p (by simpa using hp)) (by simp) eg'
  simp only [List.nil_append] at e'
  subst e'
  have hS : M.enum (g'.map fun p => M.ofVal ι p.1) = M.ofVal ι (.set l) := by
    rw [ofVal_set, ← hgl, List.map_map]; rfl
  -- What ref applies `L` to is a key, and in the domain.
  have key : ∀ k a r, Canon a → Ground a → (tie Oracle.exec w k).app L a = .ok r → ∃ p ∈ g', p.1 = a := by
    intro k a r ca ga ek
    cases k with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ek
    | succ j =>
      rw [← hL] at ek
      obtain ⟨em, -⟩ := app_lazy_ok ek
      have := (eqSound_tie Oracle.exec w apart_exec j).mem a l true ga (fun u hu => (hl u hu).1) em
      obtain ⟨y, hy, hfe⟩ := List.any_eq_true.1 this.symm
      have := canon_eq ca (hcl y hy) (ground_of_Ground ga) (ground_of_Ground (hl y hy).1) hfe
      subst this
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hgl ▸ hy : a ∈ g'.map Prod.fst)
      exact ⟨p, hp, rfl⟩
  have dom : ∀ k a A r, Canon a → Rep M ι a A → (tie Oracle.exec w k).app L a = .ok r →
      M.holds (M.mem A (M.ofVal ι (.set l))) := fun k a A r ca ra ek => by
    obtain ⟨p, hp, rfl⟩ := key k a r ca ra.1 ek
    rw [ra.2.2, ← hS]; exact (holds_mem_enum h).2 (List.mem_map_of_mem hp)
  -- The function ref computes satisfies the definition.
  have hfix : M.holds (M.eq (M.ofVal ι (.fcn g')) (M.Fcn (M.ofVal ι (.set l)) fun u =>
      M.den ((x, .exp fun _ => u) :: ("$self", .exp fun _ => M.ofVal ι (.fcn g')) :: ρ')
        (.letIn f [] (.name "$self") b) m)) := by
    have this := mkFcn_rep h hι rfl (F := fun u => M.den ((x, .exp fun _ => u) :: ("$self", .exp fun _ =>
        M.ofVal ι (.fcn g')) :: ρ') (.letIn f [] (.name "$self") b) m) hk
      (fun _ p hp => app (M.ofVal ι (.fcn g')) (fun k a A r ca ra ek rb => by
          obtain ⟨p, hp, rfl⟩ := key k a r ca ra.1 ek
          cases app_agree ek (happ p hp)
          refine ⟨rb.1, rb.2.1, ?_⟩
          rw [ra.2.2, ofVal_fcn, Fcn_apply h ((holds_mem_enum h).2 (List.mem_map_of_mem hp)), lookup_ofVal nd hp])
        n (Nat.le_refl _) p.1 _ p.2 (hcl _ (hkl p hp)) ⟨(hk p hp).1, (hk p hp).2, rfl⟩ (happ p hp)) e0
    rw [hS] at this
    exact holds_eq.2 this.2.2.symm
  -- So `CHOOSE` picks one that does, and any that does is it.
  have hc := M.chooseI (fun F => M.eq F (M.Fcn (M.ofVal ι (.set l)) fun u =>
      M.den ((x, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ') (.letIn f [] (.name "$self") b) m)) _ hfix
  generalize M.Choice (fun F => M.eq F (M.Fcn (M.ofVal ι (.set l)) fun u =>
      M.den ((x, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ') (.letIn f [] (.name "$self") b) m)) = f1 at hc ⊢
  replace hc := holds_eq.1 hc
  have this := mkFcn_rep h hι rfl (F := fun u => M.den ((x, .exp fun _ => u) :: ("$self", .exp fun _ => f1) :: ρ')
      (.letIn f [] (.name "$self") b) m) hk
    (fun _ p hp => app f1 (fun k a A r ca ra ek rb => by rw [hc, Fcn_apply h (dom k a A r ca ra ek)]; exact rb)
      n (Nat.le_refl _) p.1 _ p.2 (hcl _ (hkl p hp)) ⟨(hk p hp).1, (hk p hp).2, rfl⟩ (happ p hp)) e0
  rw [hS, ← hc] at this
  exact this

omit hw hv in
/-- `f[x \in Nat] == IF x = 0 THEN a ELSE b` (or `IF x < c`), `f` applied in `a` nowhere
and in `b` only at `x - j`, `1 <= j <= c` (`c = 1` for `x = 0`): where ref applies the function it keeps
unevaluated, it gives what the function `CHOOSE` picks gives, as that
function satisfies the definition (`natRecK_fix`, `den_pred`). -/
theorem natRec_rep {γ : NatGuard} {a' b' : Expr} (hb : b = natIf x γ a' b') (hxf : x ≠ f) (pa : PredOnly f x 0 a')
    (pb : PredOnly f x γ.bound b') {k : _root_.Nat} (hk : k ≤ n) {va r : Val} {A : U} (ca : Canon va)
    (ra : Rep M ι va A)
    (ev : (tie Oracle.exec w k).app (.lazy (.fcn (.lazy .nat) x (.letIn f [] (.name "$self") b) ρ σ)) va = .ok r) :
    Rep M ι r (M.fapply (M.den ρ' (natRec f x γ a' b') m) A) := by
  subst hb
  have hsx : ("$self" == x) = false := by simp; rintro rfl; exact hx (by simp [reserved])
  have hfI : "IF" ∉ f :: O := by
    intro hI
    rcases List.mem_cons.1 hI with e | hI
    · exact hf (e ▸ reserved_of_core (by decide))
    · exact hr.ops _ hI (reserved_of_core (by decide))
  obtain ⟨ca', cb'⟩ := cb.natIf hfI
  let sc : U → U → Scope U := fun F u =>
    (f, .exp fun _ => F) :: (x, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ'
  let G : U → U → U := fun F u =>
    M.den ((x, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ') (.letIn f [] (.name "$self") (natIf x γ a' b')) m
  have hG : ∀ F u, G F u = M.den (sc F u) (natIf x γ a' b') m := fun F u => by
    simp only [G, sc]; rw [den]; simp [den, List.lookup, hsx]
  have hxf' : (x == f) = false := by simp [hxf]
  have lo : ∀ F u o, o ∈ coreOps → (sc F u).lookup o = none := fun F u o ho => by
    have h1 : (o == f) = false := by simp; rintro rfl; exact hf (reserved_of_core ho)
    have h2 : (o == x) = false := by simp; rintro rfl; exact hx (reserved_of_core ho)
    have h3 : (o == "$self") = false := by simpa using core_ne_self ho
    simp only [sc, List.lookup, h1, h2, h3]; exact (hr.lookup_core ho).2
  -- the guard at `u`, and what it says of `u = numeral n`
  let gd : U → U := fun u => match γ with
    | .zero => M.eq u (M.ofInt 0)
    | .lt c => M.less u (M.ofInt (c : _root_.Int))
  have hIF : ∀ F u, M.den (sc F u) (natIf x γ a' b') m =
      M.cond (gd u) (M.den (sc F u) a' m) (M.den (sc F u) b' m) := fun F u => by
    have hx' : M.den (sc F u) (.name x) m = u := by simp [sc, den, List.lookup, hxf']
    unfold natIf
    rw [den_coreOp (by decide) (lo F u "IF" (by decide))]
    simp only [List.map_cons, List.map_nil]
    cases γ with
    | zero =>
      simp only [NatGuard.expr]
      rw [den_coreOp (by decide) (lo F u "=" (by decide))]
      simp only [List.map_cons, List.map_nil]
      rw [hx']; rfl
    | lt c =>
      simp only [NatGuard.expr]
      rw [den_coreOp (by decide) (lo F u "<" (by decide))]
      simp only [List.map_cons, List.map_nil]
      rw [hx']; rfl
  have hgd : ∀ n : _root_.Nat, M.holds (gd (M.numeral n)) ↔ n < γ.bound := fun n => by
    cases γ with
    | zero =>
      show M.holds (M.eq (M.numeral n) (M.ofInt 0)) ↔ n < 1
      rw [holds_eq]
      constructor
      · intro e; have := numeral_inj h (m := 0) e; omega
      · intro e; have : n = 0 := by omega
        subst this; rfl
    | lt c =>
      show M.holds (M.less (M.numeral n) (M.ofInt (c : _root_.Int))) ↔ n < c
      rw [show M.numeral n = M.ofInt (n : _root_.Int) from rfl, holds_less_ofInt h]; omega
  have agree : ∀ (kk : _root_.Nat) (F₀ F₁ u : U), (1 ≤ kk → ∃ n : _root_.Nat, u = M.numeral n ∧ kk ≤ n ∧
      ∀ j, 1 ≤ j → j ≤ kk → M.fapply F₀ (M.numeral (n - j)) = M.fapply F₁ (M.numeral (n - j))) →
      PredAgree M kk f x (sc F₀ u) (sc F₁ u) := by
    intro kk F₀ F₁ u hk'
    refine ⟨hf, hx, fun y h1 h2 => ?_, lo _ _ _ (by decide), lo _ _ _ (by decide),
      F₀, F₁, by simp [sc, List.lookup], by simp [sc, List.lookup], fun e => ?_⟩
    · have e1 : (y == f) = false := by simp [h1]
      have e2 : (y == "$self") = false := by simp [h2]
      simp only [sc, List.lookup, e1, e2]
    · obtain ⟨n, rfl, hkn, hj⟩ := hk' e
      refine ⟨hxf, M.numeral n, by simp [sc, List.lookup, hxf'], fun j hj1 hjk => ?_⟩
      rw [show M.numeral n = M.ofInt (n : _root_.Int) from rfl, subint_ofInt h,
        show (n : _root_.Int) - j = ((n - j : _root_.Nat) : _root_.Int) by omega]
      exact hj j hj1 hjk
  have hGk : ∀ F₀ F₁ (n : _root_.Nat), (∀ j, 1 ≤ j → j ≤ γ.bound → j ≤ n →
      M.fapply F₀ (M.numeral (n - j)) = M.fapply F₁ (M.numeral (n - j))) →
      G F₀ (M.numeral n) = G F₁ (M.numeral n) := fun F₀ F₁ n hj => by
    rw [hG, hG, hIF, hIF]
    by_cases hn : n < γ.bound
    · rw [cond_pos ((hgd n).2 hn), cond_pos ((hgd n).2 hn)]
      exact congrFun (den_pred ca' pa (agree 0 F₀ F₁ _ fun e => absurd e (by omega))) m
    · have hne : ¬ M.holds (gd (M.numeral n)) := fun e => hn ((hgd n).1 e)
      rw [cond_neg hne, cond_neg hne]
      exact congrFun (den_pred cb' pb (agree γ.bound F₀ F₁ _ fun _ =>
        ⟨n, rfl, by omega, fun j hj1 hjk => hj j hj1 hjk (by omega)⟩)) m
  have fix : M.Choice (fun F => M.eq F (M.Fcn M.Nat (G F))) =
      M.Fcn M.Nat (G (M.Choice fun F => M.eq F (M.Fcn M.Nat (G F)))) := natRecK_fix h γ.bound G hGk
  have hNat : M.den ρ' (.name "Nat") m = M.Nat := by
    rw [den, (hr.lookup_op (show "Nat" ∈ reserved by simp [reserved]) (by decide) (by decide)).2]; rfl
  have hD : M.den ρ' (natRec f x γ a' b') m = M.Choice fun F => M.eq F (M.Fcn M.Nat (G F)) := by
    unfold natRec; rw [den]; simp only [hNat]; rfl
  rw [hD]
  generalize M.Choice (fun F => M.eq F (M.Fcn M.Nat (G F))) = F at fix
  have hF : ∀ k a A r, Canon a → Rep M ι a A →
      (tie Oracle.exec w k).app (.lazy (.fcn (.lazy .nat) x (.letIn f [] (.name "$self") (natIf x γ a' b')) ρ σ)) a = .ok r →
      Rep M ι r (G F A) → Rep M ι r (M.fapply F A) := fun k a A r _ ra ek rb => by
    match k, ek with
    | 0, ek => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ek
    | j + 1, ek =>
      obtain ⟨em, -⟩ := app_lazy_ok ek
      have hA : M.holds (M.mem A M.Nat) := by rw [ra.2.2]; exact (memRep_nat h hι (K := j) j (Nat.le_refl _) a true ra.1 ra.2.1 em).1 rfl
      rw [fix, Fcn_apply h hA]; exact rb
  exact hF k va A r ca ra ev (recfcn_app h ihLow hs hr hN hx hxR hf hfc hfl hcdu cb F hF k hk va A r ca ra ev)

end recfcn

omit hι hw hv in
/-- **`FcnRep.raise`.** A recursive function ref keeps unevaluated, whose data `EnvRep.fcn` keeps (`L` the function
`f[x \in S] == b` in the closure `ρc`, `σc`, and `F` a fixed point of the body's meaning there: `hF`), stands for `F` to
any depth `K ≥ N`, where its closure stands for what it stands for at depth `K`. Each application at a depth `k` from `N`
up is `recfcn_app`'s, which gives the body's value, and `hF` makes it `F`'s; the body's soundness it reads is at the depths
below `k` (`ihLow`, which `ev_sound` gives wherever `EnabledOk` is known: `soundBelow_all`). -/
theorem FcnRep.raise
    (ihLow : ∀ j N', j ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e → (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    {O R : List _root_.String} {S : Val} {x f : _root_.String} {b : Expr} {ρc : Env} {ρc' : Scope U} {σc : St} {mc : Moment U}
    {L : Val} {F : U} (hx : x ∉ reserved) (hxR : x ∉ R) (hf : f ∉ reserved) (hfc : θ.fcns f = false) (hfl : θ.flat = false)
    (hcdu : θ.cdotU = false) (cb : Core θ (f :: O) (f :: R) b) (hs : StRep M ι σc mc)
    (hLe : L = .lazy (.fcn S x (.letIn f [] (.name "$self") b) ρc σc))
    (hF : ∀ k a A r, Canon a → Rep M ι a A → (tie Oracle.exec w k).app L a = .ok r →
      Rep M ι r (M.den ((x, .exp fun _ => A) :: ("$self", .exp fun _ => F) :: ρc') (.letIn f [] (.name "$self") b) mc) →
      Rep M ι r (M.fapply F A))
    {N K : _root_.Nat} (hNK : N ≤ K) (hN : FcnRep M ι w N L F) (hrK : EnvRep M ι θ Δ w K O R ρc ρc') :
    FcnRep M ι w K L F := by
  subst hLe
  intro k hk a A r ca ra ev
  by_cases hkN : k < N
  · exact hN k hkN a A r ca ra ev
  · exact hF k a A r ca ra ev
      (recfcn_app h (n := k) (fun j hj N' hj' {_ _} σ m hs ρ ρ' e v hr ce ev => ihLow j N' hj' σ m hs ρ ρ' e v hr ce ev)
        hs hrK (by omega) hx hxR hf hfc hfl hcdu cb F hF k (Nat.le_refl _) a A r ca ra ev)

omit hι hw hv in
/-- **`EnvRep.raise` beside recursive functions.** Where no operator is recursive (`θ.recs`), an environment holding
recursive functions too stands for what it stands for at any depth: the function's closure is raised, being smaller
(`EnvRep.fcn` keeps it), then `FcnRep.raise`. `EnvRep.raise` is this where the module is `Kinds.flat`, with no recursive
function to raise. -/
theorem EnvRep.raiseFcn (hrec : ∀ x, θ.recs x = false)
    (ihLow : ∀ j N', j ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e → (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    {N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (K : _root_.Nat) :
    EnvRep M ι θ Δ w K O R ρ ρ' := by
  induction hr with
  | nil hD hc => exact .nil (hD.raise hrec) hc
  | val hx hR r _ ih => exact .val hx hR r ih
  | expr hx hR cd _ _ hcd ih0 ih => exact .expr hx hR cd ih0 ih hcd
  | op hx hps hp hpR hks hfo hsl hG cd _ _ hcd ih0 ih => exact .op hx hps hp hpR hks hfo hsl (hG.raise hrec) cd ih0 ih hcd
  | setExpr hx hR cd _ _ hcd ih0 ih => exact .setExpr hx hR cd ih0 ih hcd
  | self _ ih => exact .self ih
  | fcn hf hfc hfl hL hc hN hx hxR cb hs hLe hFix _ _ hcd ihc ih =>
    refine .fcn hf hfc hfl hL hc ?_ hx hxR cb hs hLe hFix ihc ih hcd
    by_cases hNK : N ≤ K
    · exact FcnRep.raise h ihLow hx hxR hf hfc hfl hcd cb hs hLe hFix hNK hN ihc
    · exact hN.mono (by omega)
  | recNat hn _ _ hcd ih0 ih => exact .recNat hn ih0 ih hcd
  | fcnLit hf hfc hR hl _ _ hcd ih0 ih => exact .fcnLit hf hfc hR hl ih0 ih hcd
  | hide hx hO _ ih => exact .hide hx hO ih
  | hideVal hx hO _ ih => exact .hideVal hx hO ih

omit hw hv in
/-- A binder over a set with nothing kept unevaluated, of its body's values. -/
theorem binder_rep {n N : _root_.Nat}
    (ih : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    {b : Binder} {x : _root_.String} {s body : Expr} {S₀ v : Val} (hr1 : b ≠ .recfcn) (hr2 : b ≠ .select)
    (hx : x ∉ reserved) (hxR : x ∉ R) (hany : (s matches .name "$any") = false) (cb : Core θ O R body)
    (rS : Rep M ι S₀ (M.den ρ' s m)) (ev : (tie Oracle.exec w n).binder σ ρ b x S₀ body = .ok v) :
    Rep M ι v (M.den ρ' (.bind b x s body) m) := by
  generalize hc : tie Oracle.exec w n = c at ih ev
  have hB : ∀ u, Ground u → M.Wf ι u → ∀ r, c.ev σ ((x, .val u) :: ρ) body = .ok r →
      Rep M ι r (M.den ((x, .exp fun _ => M.ofVal ι u) :: ρ') body m) := fun u gu wu r er =>
    ih σ m hs _ _ body r (.val hx hxR ⟨gu, wu, rfl⟩ hr) cb er
  obtain ⟨gS, wS, eS⟩ := rS
  simp only [den]
  cases gS with
  | @set l gl =>
    have hl : ∀ u ∈ l, Ground u ∧ M.Wf ι u := fun u hu => ⟨gl u hu, wf_set.1 wS u hu⟩
    unfold Ctx.binder at ev
    cases b <;> simp only at ev ⊢
    · obtain ⟨r, er, rfl⟩ := bool_map_ok ev
      split
      · exfalso; simp_all
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eS, ofVal_set]
      exact rep_of_holds isBool_All ((all_holds h (fun _ hu _ e => test_holds hB hl hu e) (boolean_ok er)))
    · obtain ⟨r, er, rfl⟩ := bool_map_ok ev
      split
      · exfalso; simp_all
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eS, ofVal_set]
      exact rep_of_holds isBool_Ex ((ex_holds h (fun _ hu _ e => test_holds hB hl hu e) (boolean_ok er)))
    · split
      · exfalso; simp_all
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eS, ofVal_set]
      exact choose_rep h hc.symm hB hl ev
    · rw [eS, ofVal_set]; exact filter_rep h hι hc.symm hB hl ev
    · rw [eS, ofVal_set]; exact map_rep h hι hc.symm hB hl ev
    · rw [eS, ofVal_set]; exact fcn_rep h hι hc.symm hB hl ev
    · exact absurd rfl hr1
    · exact absurd rfl hr2
  | _ =>
    cases b <;> simp [Ctx.binder, Ctx.all, Ctx.any, Val.isSet, asSet, boolean, unknown, undef, throw, throwThe,
      MonadExceptOf.throw, Functor.map, Except.map, bind, Except.bind] at ev hr1 hr2


omit hι hw hv in
/-- `\\A` and `\\E` over a set with nothing kept unevaluated, where ref
tests its body at each member as every model does. -/
theorem quant_rep {n : _root_.Nat} {σ : St} {m : Moment U} {ρ : Env} {ρ' : Scope U}
    {b : Binder} {x : _root_.String} {s body : Expr} {S₀ v : Val} (hb : b = .all ∨ b = .ex)
    (hany : (s matches .name "$any") = false) (rS : Rep M ι S₀ (M.den ρ' s m))
    (hT : ∀ l, S₀ = .set l → ∀ u ∈ l, ∀ r, ((tie Oracle.exec w n).ev σ ((x, .val u) :: ρ) body >>= asBool) = .ok r →
      (M.holds (M.den ((x, .exp fun _ => M.ofVal ι u) :: ρ') body m) ↔ r = true))
    (ev : (tie Oracle.exec w n).binder σ ρ b x S₀ body = .ok v) :
    Rep M ι v (M.den ρ' (.bind b x s body) m) := by
  obtain ⟨gS, wS, eS⟩ := rS
  simp only [den]
  cases gS with
  | @set l gl =>
    unfold Ctx.binder at ev
    rcases hb with rfl | rfl <;> simp only at ev ⊢
    · obtain ⟨r, er, rfl⟩ := bool_map_ok ev
      split
      · exfalso; simp_all
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eS, ofVal_set]
      exact rep_of_holds isBool_All ((all_holds h (hT l rfl) (boolean_ok er)))
    · obtain ⟨r, er, rfl⟩ := bool_map_ok ev
      split
      · exfalso; simp_all
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eS, ofVal_set]
      exact rep_of_holds isBool_Ex ((ex_holds h (hT l rfl) (boolean_ok er)))
  | _ =>
    rcases hb with rfl | rfl <;> simp [Ctx.binder, Ctx.all, Ctx.any, boolean, unknown, throw, throwThe,
      MonadExceptOf.throw, Functor.map, Except.map] at ev

omit hv in
/-- `UNCHANGED e` where ref answers, of `e` as every model has it where ref
gives it a value. -/
theorem unchanged_rep {n N O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') {e : Expr} (ce : Core θ O R e)
    (ihe : ∀ σ' m', StRep M ι σ' m' → ∀ v, (tie Oracle.exec w n).ev σ' ρ e = .ok v → Rep M ι v (M.den ρ' e m'))
    {b : Bool} (eb : (tie Oracle.exec w n).unchanged σ ρ e = .ok b) :
    Rep M ι (.bool b) (M.eq (M.prime (M.den ρ' e) m) (M.den ρ' e m)) := by
  obtain ⟨cur, nxt, p⟩ := σ
  have hs' := hs
  obtain ⟨hp, -, hnxt⟩ := hs'
  unfold Ctx.unchanged at eb
  cases p
  · simp only [St.primed, St.cur, St.nxt, Bool.false_eq_true, ↓reduceIte] at eb
    have hmp : m.primed = false := by cases e : m.primed; rfl; exact absurd (hp e) (by simp)
    unfold prime; rw [hmp]; simp only [Bool.false_eq_true, ↓reduceIte]
    split at eb
    · rename_i hk
      cases eb
      rw [const_den hw 100 hr ce hk _ m]
      exact rep_of_holds isBool_eq (by simp [holds_eq])
    · obtain ⟨v1, e1, eb⟩ := bind_ok eb
      obtain ⟨v2, e2, eb⟩ := bind_ok eb
      have r1 := ihe (.mk cur nxt true) { m with cur := m.nxt, primed := true }
        ⟨fun _ => rfl, fun x v' hx => by
          simp only [↓reduceIte, Option.bind_eq_some_iff] at hx
          obtain ⟨t, ht, hx⟩ := hx
          exact hnxt rfl t ht x v' hx, fun h => by cases h⟩ v1 e1
      have r2 := ihe _ m hs v2 e2
      exact eq_rep h hι r1 r2 eb
  · simp [St.primed, undef, throw, throwThe, MonadExceptOf.throw] at eb


/-- `UNCHANGED x` of `x` one of `Nat`, `Int` and `STRING`, which ref finds
of constant level and so TRUE without evaluating it: the set is the same
in the next state. -/
theorem unchanged_builtin {n N O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') {x : _root_.String} (hx : x ∈ ["Nat", "Int", "STRING"])
    {b : Bool} (eb : (tie Oracle.exec w n).unchanged σ ρ (.name x) = .ok b) :
    Rep M ι (.bool b) (M.eq (M.prime (M.den ρ' (.name x)) m) (M.den ρ' (.name x) m)) := by
  obtain ⟨cur, nxt, p⟩ := σ
  obtain ⟨hp, -, -⟩ := hs
  have hk : (tie Oracle.exec w n).constLevel 100 ρ (.name x) = true := by
    have hx' : x = "Nat" ∨ x = "Int" ∨ x = "STRING" := by simpa using hx
    obtain ⟨l1, -⟩ := hr.lookup_op (o := x) (by rcases hx' with rfl | rfl | rfl <;> simp [reserved])
      (by rcases hx' with rfl | rfl | rfl <;> decide) (by rcases hx' with rfl | rfl | rfl <;> decide)
    have hxv := hv x (by rcases hx' with rfl | rfl | rfl <;> simp)
    simp only [Ctx.constLevel, lookup_eq, hw, l1, tie_w]
    rcases hx' with rfl | rfl | rfl <;> simp [hxv]
  unfold Ctx.unchanged at eb
  cases p
  · simp only [St.primed, Bool.false_eq_true, ↓reduceIte, hk] at eb
    cases eb
    have hmp : m.primed = false := by cases e : m.primed; rfl; exact absurd (hp e) (by simp)
    unfold prime; rw [hmp]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [const_den_set hw 100 hr (.builtin hx) hk _ m]
    exact rep_of_holds isBool_eq (by simp [holds_eq])
  · simp [St.primed, undef, throw, throwThe, MonadExceptOf.throw] at eb

omit h hι hw hv in
/-- A product kept unevaluated is of its factors. -/
theorem product_lazy {vs : List Val} {L : Lazy} (e : Ctx.product vs = .ok (.lazy L)) : L = .product vs := by
  unfold Ctx.product at e
  split at e
  · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e
  split at e
  · cases e
  split at e
  · split at e
    · cases e
    · cases e; rfl
  · cases e; rfl

omit h hι hv hw in
/-- A recursive operator's call ref evaluates stands for the value ref
finds: of each operator with the values `n` expansions fix, the body
means that value (`ihAny`, in the scope it gives that operator), so
`n + 1` expansions fix it, and the operator has it. -/
theorem staged_call {n N : _root_.Nat}
    (ihAny : ∀ N', n ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (hN : n < N) {σ : St} {m : Moment U} (hs : StRep M ι σ m) {env : Env} {O₁ R₁ : List _root_.String} {d : Expr}
    (cd : Core θ O₁ R₁ d) {v : Val} (ev : (tie Oracle.exec w n).ev σ env d = .ok v)
    {i : _root_.Nat} {T : (_root_.Nat × List (Arg U) × Moment U → U) → _root_.Nat × List (Arg U) × Moment U → U} {H : _root_.Nat × List (Arg U) × Moment U → U}
    {as : List (Arg U)} {call : Exp U} (hcall : ∀ m, call m = H (i, as, m))
    (hf : ∀ b v, fixedAt T (N + θ.shift w) b = some v → H b = v)
    (hvs : ∀ j, j < N → ∀ H' : _root_.Nat × List (Arg U) × Moment U → U, (∀ b v, fixedAt T (j + θ.shift w) b = some v → H' b = v) →
      ∃ σ'', EnvRep M ι θ Δ w j O₁ R₁ env σ'' ∧ ∀ m, M.den σ'' d m = T H' (i, as, m)) :
    Rep M ι v (call m) := by
  have each : ∀ G' : _root_.Nat × List (Arg U) × Moment U → U, (∀ a v, fixedAt T (n + θ.shift w) a = some v → G' a = v) →
      Rep M ι v (T G' (i, as, m)) := fun G' hG' => by
    obtain ⟨σ'', r'', e''⟩ := hvs n hN G' hG'
    rw [← e'' m]; exact ihAny n (Nat.le_refl _) σ m hs _ _ d v r'' cd ev
  have hfix : fixedAt T (n + θ.shift w + 1) (i, as, m) = some (M.ofVal ι v) := fixedAt_of fun G' hG' => (each G' hG').2.2
  have r := each (fun a => (fixedAt T (n + θ.shift w) a).getD M.default) fun a w hw => by simp [hw]
  rw [hcall m, hf _ _ (fixedAt_le (by omega) hfix)]
  exact ⟨r.1, r.2.1, rfl⟩

end

omit h in
/-- Where a world has no universe of states and no answer of its own, ref answers no `ENABLED` of the current state. -/
theorem eval_enabled_cur_blind {w : World} (hw : w.defs = Δ) (hst : w.states = none) (hen : w.enabled = none)
    {N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {n : _root_.Nat} {σ : St} (hp : σ.primed = false)
    {A : Expr} {v : Val} (ev : (tie Oracle.exec w n).eval σ ρ (.op "ENABLED" [A]) = .ok v) : False := by
  have hl := hr.lookup_op (show "ENABLED" ∈ reserved by simp [reserved]) (by decide) (by decide)
  have hl' : (tie Oracle.exec w n).lookup ρ "ENABLED" = none := by rw [lookup_eq, hw]; exact hl.1
  generalize hc : tie Oracle.exec w n = c at hl' ev
  have hcw : c.w = w := by rw [← hc, tie_w]
  simp only [Ctx.eval] at ev
  rw [op_enabled_cur c hl' hp (by rw [hcw]; exact hst), hcw, hen] at ev
  simp [unknown, throw, throwThe, MonadExceptOf.throw] at ev

omit h in
/-- Where a world has no universe of states and no answer of its own, ref answers no `ENABLED`: `ENABLED` is vacuously
as every model has it. -/
theorem enabledOk_blind {w : World} (hw : w.defs = Δ) (hst : w.states = none) (hen : w.enabled = none ∧ w.cdot = none) :
    EnabledOk M ι θ Δ w := by
  refine ⟨fun _ n N O R σ m hs ρ ρ' A v hr ce ev => ?_, ?_⟩
  · exfalso
    cases hp : σ.primed
    · exact eval_enabled_cur_blind hw hst hen.1 hr hp ev
    · have hl := hr.lookup_op (show "ENABLED" ∈ reserved by simp [reserved]) (by decide) (by decide)
      have hl' : (tie Oracle.exec w n).lookup ρ "ENABLED" = none := by rw [lookup_eq, hw]; exact hl.1
      generalize hc : tie Oracle.exec w n = c at hl' ev
      simp only [Ctx.eval] at ev
      rw [op_enabled_primed c hl' hp] at ev
      unfold Ctx.whole at ev
      split at ev
      · simp [unknown, throw, throwThe, MonadExceptOf.throw] at ev
      · obtain ⟨cur, nxt, p⟩ := σ
        cases nxt with
        | none => simp only [St.nxt] at ev; cases ev
        | some t =>
          simp only [St.nxt] at ev
          cases n with
          | zero => simp [← hc, tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
          | succ n =>
            subst hc
            obtain ⟨u, eu, -⟩ := ok_map ev
            exact eval_enabled_cur_blind hw hst hen.1 hr rfl eu
  · intro n N O R σ m hs ρ ρ' A B v _ hr ca cb ev
    exfalso
    have hl := hr.lookup_op (show "\\cdot" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl' : (tie Oracle.exec w n).lookup ρ "\\cdot" = none := by rw [lookup_eq, hw]; exact hl.1
    generalize hc : tie Oracle.exec w n = c at hl' ev
    have hcw : c.w = w := by rw [← hc, tie_w]
    simp only [Ctx.eval, Ctx.op, hl', Ctx.cdot, hcw, hen.2] at ev
    split at ev <;> cases ev

end Manyanlib.Ref.Spec.Model
