import Manyanlib.Ref.Spec.Binders
import Manyanlib.Ref.Spec.Lazy
import Manyanlib.Ref.Mono
import Manyanlib.Ref.Spec.Local
import Manyanlib.Ref.Spec.Recursive

/-!
# Ref's evaluator, in every model

Where ref's evaluator gives a value of an expression of a fragment
(`Core`), every model of TLAPS's axioms gives the expression, as `den`
means it, that value (`ev_sound`), its state standing for the moment
(`StRep`) and the module's definitions for their meanings (`DefsRep`).
The fragment: literals, `BOOLEAN`, state variables, primed or not, and
`UNCHANGED e`; names bound to values or to definitions, the module's or
`LET x == d`; operators, the module's or `LET F(x, ...) == d`, applied to
expressions; `IF`, `~`, `/\`, `\/`, `=>`, `<=>`, `=`, `#`, `\in` and `\notin`
(of `Nat`, `Int`, `SUBSET`, `Seq`, `[A -> B]`, `\X` and record sets too),
`\subseteq` (of those on either side: where ref answers, it enumerated the
left, `subseteq_setRep`), `\subset`, `\supseteq`, `\supset`,
`\cup`, `\cap`, `\`, `UNION`, `{...}`, `<<...>>`, `a..b`, `DOMAIN`, `f[a]`,
`+`, `-`, `*`, `\div`, `%`, `<`, `<=`, `>`, `>=`, unary `-`; `Len`, `Head`,
`Tail`, `\o`, `Append`, `SubSeq`, `Cardinality`, `^`, `IsFiniteSet` (`Cardinality`,
`IsFiniteSet` and `PrintT` of those sets too: of one not enumerated, ref answers only
that one it finds infinite is not finite, `preSet_rep`, `not_isFinite`); over a set, `\A`, `\E`, `CHOOSE`,
`{x \in S : P}`, `{e : x \in S}` and `[x \in S |-> e]`, of a set kept
unevaluated too where it is applied or under `DOMAIN` (`map_app_rep`, its
body not mentioning `$self`, which ref binds to it as it applies it); recursive
functions `f[x \in S] == e` over a set ref enumerates (`recfcn_rep`: ref's
function is the one `CHOOSE` picks, the only one satisfying the
definition, as ref finds `e`'s values with `f` applied only deeper), `S`
a value or a set expression such as `SUBSET T` (`recfcnSet`: where ref
answers, it enumerated `S`);
`LET f[x \in Nat] == IF x = 0 THEN a ELSE b IN e`, `f` applied in `a`
nowhere and in `b` only at `x - 1` (`natRec_rep`); `SelectSeq(s, LAMBDA x : P)` of a sequence (`selectOf_seq`); `STRING` as a set; records
`[h1 |-> e1, ...]`; `[f EXCEPT ![k]... = e, ...]`, `@` in `e`; and `CASE`,
with `OTHER` or not. `sem_sound` states it at a step between two states.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

/-- What the fragment reads of each operator's name: which of its
parameters are operators (`params`), and whether it is a set it may keep
unevaluated (`sets`), applied only where a set may be. -/
structure Kinds where
  params : _root_.String → List Bool
  sets : _root_.String → Bool := fun _ => false
  /-- The recursive operators: none is an operator's argument. -/
  recs : _root_.String → Bool := fun _ => false

instance : CoeFun Kinds (fun _ => _root_.String → List Bool) := ⟨Kinds.params⟩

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
  "$self" :: "$in" :: "'" :: "UNCHANGED" :: "[A]_" :: "<<A>>_" :: "ENABLED" :: "Nat" :: "Int" :: "STRING" :: "SUBSET" :: "Seq" :: "->" :: "\\X" :: "\\EE" :: "\\AA" :: coreOps ++ prelude.map (·.1)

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

/-- `IF x = 0 THEN a ELSE b`. -/
def natIf (x : _root_.String) (a b : Expr) : Expr := .op "IF" [.op "=" [.name x, .int 0], a, b]

/-- `f[x \in Nat] == IF x = 0 THEN a ELSE b`, as ref parses it. -/
def natRec (f x : _root_.String) (a b : Expr) : Expr :=
  .bind .recfcn x (.name "Nat") (.letIn f [] (.name "$self") (natIf x a b))

/-- Whether `o`'s `i`th parameter is an operator, as `θ` has it. -/
def kindAt (θ : Kinds) (o : _root_.String) (i : _root_.Nat) : Bool := (θ o).getD i false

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
operator that is no set and not recursive. It may take operators itself
(of any order): the callee applies its parameter to expressions only, as
TLA⁺ has them first-order, so such an operator's own operator parameters
are bound to expressions, and where it applies one, ref answers an error. -/
def OpArgOk (θ : Kinds) (R : List _root_.String) : Expr → Prop
  | .lambda ps _ => ps ≠ [] ∧ ∀ p ∈ ps, p ∉ reserved ∧ p ∉ R
  | .name g => g ∉ reserved ∧ g ∉ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"] ∧ g ∉ R ∧
      θ.sets g = false ∧ θ.recs g = false
  | _ => False

mutual
/-- The expressions the theorem covers, with `O` the operators in scope
and `R` the recursive functions (`f[x \in S] == e`, `f` applied in `e`):
literals, names (`BOOLEAN`, or bound to values or definitions, not
operators), the operators `coreOps`, operators defined by `LET` applied
to expressions, and the binders over a set but recursive functions and
`SelectSeq`; `\A`, `\E`, `CHOOSE` and `{e : x \in S}` over set
expressions too; recursive functions `f[x \in S] == e`, `f` applied in
`e`. A name bound is no recursive function's, as TLA⁺ has no
name bound twice. -/
inductive Core (θ : Kinds) : List _root_.String → List _root_.String → Expr → Prop
  | bool {O R} (b : Bool) : Core θ O R (.bool b)
  | int {O R} (k : _root_.Int) : Core θ O R (.int k)
  | str {O R} (s : _root_.String) : Core θ O R (.str s)
  | name {O R x} : x ∉ reserved → x ∉ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"] → x ∉ O → x ∉ R →
      Core θ O R (.name x)
  | op {O R o} {args : List Expr} : o ∈ coreOps → (∀ a ∈ args, Core θ O R a) → Core θ O R (.op o args)
  | call {O R o} {args : List Expr} : o ∈ O → (∀ a ∈ args, opArgLike O a = false → Core θ O R a) →
      (∀ a ∈ args, ∀ ps b, a = .lambda ps b → Core θ O R b) →
      (∀ j a, args[j]? = some a → opArgLike O a = true → kindAt θ o j = true ∧ OpArgOk θ R a) → o ∉ R →
      θ.sets o = false → Core θ O R (.op o args)
  | bind {O R} {b : Binder} {x : _root_.String} {s body : Expr} : b ≠ .recfcn → b ≠ .select → x ∉ reserved →
      x ∉ R → Core θ O R s → Core θ O R body → Core θ O R (.bind b x s body)
  | select {O R} {x : _root_.String} {s body : Expr} : x ∉ reserved → x ∉ R → Core θ O R s → Core θ O R body →
      Core θ O R (.bind .select x s body)
  | quant {O R} {b : Binder} {x : _root_.String} {s body : Expr} : (b = .all ∨ b = .ex ∨ b = .choose ∨ b = .map) →
      x ∉ reserved → x ∉ R → SetE θ O R s → Core θ O R body → Core θ O R (.bind b x s body)
  | fcnX {O R} {x : _root_.String} {Ss : List Expr} {body : Expr} : x ∉ reserved → x ∉ R →
      (∀ s ∈ Ss, Core θ O R s) → Core θ O R body → Core θ O R (.bind .fcn x (.op "\\X" Ss) body)
  | letIn {O R} {x : _root_.String} {d body : Expr} : x ∉ reserved → x ∉ R → Core θ O R d → Core θ O R body →
      Core θ O R (.letIn x [] d body)
  | letSet {O R} {x : _root_.String} {d body : Expr} : x ∉ reserved → x ∉ R → SetE θ O R d → Core θ (x :: O) R body →
      Core θ O R (.letIn x [] d body)
  | prime {O R e} : Core θ O R e → Core θ O R (.op "'" [e])
  | unchanged {O R e} : Core θ O R e → Core θ O R (.op "UNCHANGED" [e])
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
      Core θ (opsIn ps (θ x) ++ O) R d → Core θ (x :: O) R body → Core θ O R (.letIn x ps d body)
  | record {O R} {fs : List (_root_.String × Expr)} : (∀ fe ∈ fs, Core θ O R fe.2) → Core θ O R (.record fs)
  | except {O R} {f : Expr} {us : List (List Expr × Expr)} : "@" ∉ R → Core θ O R f → (∀ q ∈ us, ∀ k ∈ q.1, Core θ O R k) →
      (∀ q ∈ us, Core θ O R q.2) → Core θ O R (.except f us)
  | case {O R} {arms : List (Expr × Expr)} {other : Option Expr} : (∀ a ∈ arms, Core θ O R a.1) →
      (∀ a ∈ arms, Core θ O R a.2) → (∀ o ∈ other, Core θ O R o) → Core θ O R (.case arms other)
  | recfcn {O R} {x f : _root_.String} {s b : Expr} : x ∉ reserved → x ∉ R → f ∉ reserved → Core θ O R s →
      Core θ (f :: O) (f :: R) b → Core θ O R (.bind .recfcn x s (.letIn f [] (.name "$self") b))
  | recfcnSet {O R} {x f : _root_.String} {s b : Expr} : x ∉ reserved → x ∉ R → f ∉ reserved → SetE θ O R s →
      (Expr.letIn f [] (.name "$self") b).byPred x = false →
      Core θ (f :: O) (f :: R) b → Core θ O R (.bind .recfcn x s (.letIn f [] (.name "$self") b))
  | appSelf {O R f a} : f ∈ O → f ∈ R → Core θ O R a → Core θ O R (.op "app" [.name f, a])
  | appMap {O R} {x : _root_.String} {s body a : Expr} : x ∉ reserved → x ∉ R → SetE θ O R s → Core θ O R body →
      ¬ Mentions "$self" body → Core θ O R a → Core θ O R (.op "app" [.bind .fcn x s body, a])
  | letRecNat {O R} {f x : _root_.String} {a b body : Expr} : f ∉ reserved → x ∉ reserved → x ∉ R → x ≠ f →
      Core θ (f :: O) (f :: R) (natIf x a b) → PredOnly f x false a → PredOnly f x true b →
      Core θ (f :: O) (f :: R) body → Core θ O R (.letIn f [] (natRec f x a b) body)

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
  | call {O R o} {args : List Expr} : o ∈ O → (∀ a ∈ args, opArgLike O a = false → Core θ O R a) →
      (∀ a ∈ args, ∀ ps b, a = .lambda ps b → Core θ O R b) →
      (∀ j a, args[j]? = some a → opArgLike O a = true → kindAt θ o j = true ∧ OpArgOk θ R a) → o ∉ R →
      SetE θ O R (.op o args)
  | unionMap {O R x s b} : x ∉ reserved → x ∉ R → SetE θ O R s → SetE θ O R b →
      SetE θ O R (.op "UNION" [.bind .map x s b])
  | unionEnum {O R} {bs : List Expr} : (∀ b ∈ bs, SetE θ O R b) → SetE θ O R (.op "UNION" [.op "{}" bs])
  | unionSet {O R a} : SetE θ O R a → SetE θ O R (.op "UNION" [a])
  | domMap {O R} {x : _root_.String} {s body : Expr} : x ∉ reserved → x ∉ R → SetE θ O R s → Core θ O R body →
      SetE θ O R (.op "DOMAIN" [.bind .fcn x s body])
  | mapApp {O R} {x : _root_.String} {s body a : Expr} : x ∉ reserved → x ∉ R → SetE θ O R s → SetE θ O R body →
      ¬ Mentions "$self" body → Core θ O R a → SetE θ O R (.op "app" [.bind .fcn x s body, a])
  | recApp {O R} {fs : List (_root_.String × Expr)} {a : Expr} : (∀ fe ∈ fs, SetE θ O R fe.2) → Core θ O R a →
      SetE θ O R (.op "app" [.record fs, a])
  | tupleApp {O R} {bs : List Expr} {a : Expr} : (∀ b ∈ bs, SetE θ O R b) → Core θ O R a →
      SetE θ O R (.op "app" [.op "<<>>" bs, a])
  | prime {O R e} : SetE θ O R e → SetE θ O R (.op "'" [e])
  | letIn {O R} {x : _root_.String} {d body : Expr} : x ∉ reserved → x ∉ R → Core θ O R d → SetE θ O R body →
      SetE θ O R (.letIn x [] d body)
  | letSet {O R} {x : _root_.String} {d body : Expr} : x ∉ reserved → x ∉ R → SetE θ O R d →
      SetE θ (x :: O) R body → SetE θ O R (.letIn x [] d body)
  | letOp {O R} {x : _root_.String} {ps : List _root_.String} {d body : Expr} : x ∉ reserved → ps ≠ [] →
      (∀ p ∈ ps, p ∉ reserved) → (∀ p ∈ ps, p ∉ R) → (∀ p ∈ opsIn ps (θ x), ∀ j, kindAt θ p j = false) →
      Core θ (opsIn ps (θ x) ++ O) R d → SetE θ (x :: O) R body → SetE θ O R (.letIn x ps d body)
end

/-- The set expressions whose value pins the set, as a recursive
operator's body must for finite expansion to fix its calls: `Core`,
`SUBSET` of `Core`, `IF` of two, and calls of recursive operators that
are sets (whose bodies are such, `OpBody`). -/
inductive FinSet (θ : Kinds) : List _root_.String → List _root_.String → Expr → Prop
  | core {O R e} : Core θ O R e → FinSet θ O R e
  | subset {O R a} : Core θ O R a → FinSet θ O R (.op "SUBSET" [a])
  | ite {O R p a b} : Core θ O R p → FinSet θ O R a → FinSet θ O R b → FinSet θ O R (.op "IF" [p, a, b])
  | call {O R o} {args : List Expr} : o ∈ O → (∀ a ∈ args, opArgLike O a = false → Core θ O R a) →
      (∀ a ∈ args, ∀ ps b, a = .lambda ps b → Core θ O R b) →
      (∀ j a, args[j]? = some a → opArgLike O a = true → kindAt θ o j = true ∧ OpArgOk θ R a) → o ∉ R →
      θ.sets o = true → θ.recs o = true → FinSet θ O R (.op o args)

omit h in
theorem FinSet.setE {θ O R e} : FinSet θ O R e → SetE θ O R e
  | .core c => .core c
  | .subset c => .subset (.core c)
  | .ite cp ca cb => .ite cp ca.setE cb.setE
  | .call ho ha hl hk hR _ _ => .call ho ha hl hk hR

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
theorem OpBody.setE {θ x O R d} (c : OpBody θ x O R d) : SetE θ O R d := by
  unfold OpBody at c; split at c
  · exact c.1
  · exact .core c

omit h in
theorem OpBody.fin {θ x O R d} (c : OpBody θ x O R d) (hs : θ.sets x = true) (hr : θ.recs x = true) :
    FinSet θ O R d := by
  unfold OpBody at c; simp only [hs, ↓reduceIte] at c; exact c.2 hr

omit h in
/-- `Nat`, `Int` and `STRING`, the subscripts of `Core.boxSet`, are set expressions. -/
theorem SetE.builtin {θ O R x} (hx : x ∈ ["Nat", "Int", "STRING"]) : SetE θ O R (.name x) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact .nat
  · exact .int
  · exact .string

/-- What `LET f[x \in Nat] == IF x = 0 THEN a ELSE b` asks of `f`, `x`,
`a` and `b`: `f` applied in `a` nowhere, in `b` only at `x - 1`. -/
structure NatRecOk (θ : Kinds) (O R : List _root_.String) (f x : _root_.String) (a b : Expr) : Prop where
  hf : f ∉ reserved
  hx : x ∉ reserved
  hxR : x ∉ R
  hxf : x ≠ f
  core : Core θ (f :: O) (f :: R) (natIf x a b)
  pa : PredOnly f x false a
  pb : PredOnly f x true b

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
      OpBody θ x (opsIn ps (θ x) ++ OD) RD d ∧ x ∈ OD) ∨
    (∃ d, Δ.lookup x = some (.expr d []) ∧ Δ'.lookup x = some (.exp (M.den Δ' d)) ∧ SetE θ OD RD d ∧ x ∈ OD ∧
      x ∉ RD) ∨
    (∃ y a b, Δ.lookup x = some (.expr (natRec x y a b) []) ∧ Δ'.lookup x = some (.exp (M.den Δ' (natRec x y a b))) ∧
      NatRecOk θ OD RD x y a b ∧ x ∈ OD ∧ x ∈ RD) ∨
    (∃ d, (Δ.lookup x = some (.expr d []) ∨ ∃ ps, Δ.lookup x = some (.op ps d [])) ∧
      (x ∈ OD → ∃ ps, ps ≠ [] ∧ Δ.lookup x = some (.op ps d [])) ∧ x ∈ RD)
termination_by N

omit h in
/-- `DefsRep` to a depth holds to a lesser one. -/
theorem DefsRep.mono {N N' : _root_.Nat} {Δ' : Scope U} {OD RD : List _root_.String}
    (hD : DefsRep M ι θ Δ N Δ' OD RD) (hN : N' ≤ N) : DefsRep M ι θ Δ N' Δ' OD RD := by
  rw [DefsRep.eq_1] at hD ⊢
  refine ⟨hD.1, hD.2.1, fun x hx => ?_⟩
  rcases hD.2.2 x hx with h0 | h0 | h0 | ⟨ps, d, G, h1, h2, hG, rest⟩ | h0 | h0 | h0
  · exact .inl h0
  · exact .inr (.inl h0)
  · exact .inr (.inr (.inl h0))
  · refine .inr (.inr (.inr (.inl ⟨ps, d, G, h1, h2, hG.imp id fun ⟨hr, i, T, H, hG, hT, hf, hv⟩ =>
      ⟨hr, i, T, H, hG, hT, fun b v e => hf b v (fixedAt_le hN e), fun j hj => hv j (by omega)⟩, rest⟩)))
  · exact .inr (.inr (.inr (.inr (.inl h0))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h0)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr h0)))))

omit h in
/-- `DefsRep` reads `Δ` only through its lookups. -/
theorem DefsRep.congr {Δ₁ Δ₂ : Env} (hl : ∀ x, Δ₁.lookup x = Δ₂.lookup x) :
    ∀ {N : _root_.Nat} {Δ' : Scope U} {OD RD : List _root_.String},
    DefsRep M ι θ Δ₁ N Δ' OD RD → DefsRep M ι θ Δ₂ N Δ' OD RD
  | N, Δ', OD, RD, hD => by
    rw [DefsRep.eq_1] at hD ⊢
    simp only [hl] at hD ⊢
    refine ⟨hD.1, hD.2.1, fun x hx => ?_⟩
    rcases hD.2.2 x hx with h0 | h0 | h0 | ⟨ps, d, G, h1, h2, hG, rest⟩ | h0 | h0 | h0
    · exact .inl h0
    · exact .inr (.inl h0)
    · exact .inr (.inr (.inl h0))
    · refine .inr (.inr (.inr (.inl ⟨ps, d, G, h1, h2, hG.imp id fun ⟨hr, i, T, H, hG, hT, hf, hv⟩ =>
        ⟨⟨hr.1, cyclic?_congr hl ▸ hr.2⟩, i, T, H, hG, hT, hf, fun j hj G' hG' => ?_⟩, rest⟩)))
      obtain ⟨Δ'', hD'', e⟩ := hv j hj G' hG'
      exact ⟨Δ'', DefsRep.congr hl hD'', e⟩
    · exact .inr (.inr (.inr (.inr (.inl h0))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h0)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr h0)))))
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
def OpMeans (M : Model U) (ι : _root_.String → U) (θ : Kinds) (Δ : Env) (N : _root_.Nat) (x : _root_.String)
    (ps : List _root_.String) (ks : List Bool) (d : Expr) (ρ₀ : Env) (ρ₀' : Scope U) (O₀ R₀ : List _root_.String)
    (G : List (Arg U) → Exp U) : Prop :=
  (∀ as, Fits ks as → G as = M.den (M.bindParams ps as ++ ρ₀') d) ∨
    (ρ₀ = [] ∧ (θ.recs x = true ∧ cyclic? Δ x = true) ∧
      ∃ (i : _root_.Nat) (T : (_root_.Nat × List (Arg U) × Moment U → U) → _root_.Nat × List (Arg U) × Moment U → U) (H : _root_.Nat × List (Arg U) × Moment U → U),
      (∀ a, G a.1 a.2 = H (i, a)) ∧
      (∀ a, M.den (M.bindParams ps a.1 ++ ρ₀') d a.2 = T H (i, a)) ∧
      (∀ b v, fixedAt T N b = some v → H b = v) ∧
      ∀ j, j < N → ∀ H' : _root_.Nat × List (Arg U) × Moment U → U, (∀ b v, fixedAt T j b = some v → H' b = v) →
        ∃ Δ'', DefsRep M ι θ Δ j Δ'' O₀ R₀ ∧ ∀ a, M.den (M.bindParams ps a.1 ++ Δ'') d a.2 = T H' (i, a))

omit h in
theorem OpMeans.mono {N N' x ps ks d ρ₀ ρ₀' O₀ R₀} {G : List (Arg U) → Exp U}
    (hm : OpMeans M ι θ Δ N x ps ks d ρ₀ ρ₀' O₀ R₀ G) (hN : N' ≤ N) : OpMeans M ι θ Δ N' x ps ks d ρ₀ ρ₀' O₀ R₀ G :=
  hm.imp id fun ⟨h0, hr, i, T, H, hG, hT, hf, hv⟩ =>
    ⟨h0, hr, i, T, H, hG, hT, fun b v e => hf b v (fixedAt_le hN e), fun j hj => hv j (by omega)⟩

/-- Names bound as ref binds them, each to what it stands for: a value to
its element, an expression (a definition, `LET x == d`) to its meaning
where it is defined, an operator (`LET x(ps) == d`) to its body's meaning
of its arguments, a recursive function to the function, to depth `N`;
beneath them the module's definitions; `O` the names of the operators,
`R` of the recursive functions. -/
inductive EnvRep (M : Model U) (ι : _root_.String → U) (θ : Kinds) (Δ : Env) (w : World) (N : _root_.Nat) :
    List _root_.String → List _root_.String → Env → Scope U → Prop
  | nil {Δ' : Scope U} {OD RD} : DefsRep M ι θ Δ N Δ' OD RD → EnvRep M ι θ Δ w N OD RD [] Δ'
  | val {O R x v u ρ ρ'} : x ∉ reserved → x ∉ R → Rep M ι v u → EnvRep M ι θ Δ w N O R ρ ρ' →
      EnvRep M ι θ Δ w N O R ((x, .val v) :: ρ) ((x, .exp fun _ => u) :: ρ')
  | expr {O R O₀ R₀ x d ρ₀ ρ₀' ρ ρ'} : x ∉ reserved → x ∉ R → Core θ O₀ R₀ d → EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀' →
      EnvRep M ι θ Δ w N O R ρ ρ' → EnvRep M ι θ Δ w N O R ((x, .expr d ρ₀) :: ρ) ((x, .exp (M.den ρ₀' d)) :: ρ')
  | op {O R O₀ R₀ x ps ks kf d ρ₀ ρ₀' ρ ρ'} {G : List (Arg U) → Exp U} : x ∉ reserved → ps ≠ [] →
      (∀ p ∈ ps, p ∉ reserved) → (∀ p ∈ ps, p ∉ R₀) →
      (∀ j, kindAt θ x j = true → ks.getD j false = true ∧ kf.getD j false = true) →
      (∀ p ∈ opsIn ps ks, ∀ j, kindAt θ p j = false) → OpMeans M ι θ Δ N x ps kf d ρ₀ ρ₀' O₀ R₀ G →
      OpBody θ x (opsIn ps ks ++ O₀) R₀ d → EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀' → EnvRep M ι θ Δ w N O R ρ ρ' →
      EnvRep M ι θ Δ w N (x :: O) R ((x, .op ps d ρ₀) :: ρ) ((x, .op G) :: ρ')
  | setExpr {O R O₀ R₀ x d ρ₀ ρ₀' ρ ρ'} : x ∉ reserved → x ∉ R → SetE θ O₀ R₀ d → EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀' →
      EnvRep M ι θ Δ w N O R ρ ρ' →
      EnvRep M ι θ Δ w N (x :: O) R ((x, .expr d ρ₀) :: ρ) ((x, .exp (M.den ρ₀' d)) :: ρ')
  | self {O R L F ρ ρ'} : EnvRep M ι θ Δ w N O R ρ ρ' →
      EnvRep M ι θ Δ w N O R (("$self", .val L) :: ρ) (("$self", .exp fun _ => F) :: ρ')
  | fcn {O R f L F ρ₀ ρ ρ'} : f ∉ reserved → ρ₀.lookup "$self" = some (.val L) → L.canon = L → FcnRep M ι w N L F →
      EnvRep M ι θ Δ w N O R ρ ρ' →
      EnvRep M ι θ Δ w N (f :: O) (f :: R) ((f, .expr (.name "$self") ρ₀) :: ρ) ((f, .exp fun _ => F) :: ρ')
  | recNat {O R O₀ R₀ f x a b ρ₀ ρ₀' ρ ρ'} : NatRecOk θ O₀ R₀ f x a b → EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀' →
      EnvRep M ι θ Δ w N O R ρ ρ' →
      EnvRep M ι θ Δ w N (f :: O) (f :: R) ((f, .expr (natRec f x a b) ρ₀) :: ρ)
        ((f, .exp (M.den ρ₀' (natRec f x a b))) :: ρ')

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
    (∀ p ∈ opsIn ps ks, ∀ j, kindAt θ p j = false) ∧ OpMeans M ι θ Δ N x ps kf d ρ₀ ρ₀' O₀ R₀ G ∧
    OpBody θ x (opsIn ps ks ++ O₀) R₀ d ∧ EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀'

omit h in
theorem EnvRep.mono {w N N' O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hN : N' ≤ N) :
    EnvRep M ι θ Δ w N' O R ρ ρ' := by
  induction hr with
  | nil hD => exact .nil (hD.mono hN)
  | val hx hR r _ ih => exact .val hx hR r ih
  | expr hx hR cd _ _ ih0 ih => exact .expr hx hR cd ih0 ih
  | op hx hps hp hpR hks hfo hG cd _ _ ih0 ih => exact .op hx hps hp hpR hks hfo (hG.mono hN) cd ih0 ih
  | setExpr hx hR cd _ _ ih0 ih => exact .setExpr hx hR cd ih0 ih
  | self _ ih => exact .self ih
  | fcn hf hL hc hF _ ih => exact .fcn hf hL hc (hF.mono hN) ih
  | recNat hn _ _ ih0 ih => exact .recNat hn ih0 ih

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
      L.canon = L ∧ ρ'.lookup x = some (.exp fun _ => F) ∧ FcnRep M ι w N L F ∧ x ∈ O ∧ x ∈ R) ∨
    (∃ O₀ R₀ y a b ρ₀ ρ₀', (ρ.lookup x <|> Δ.lookup x) = some (.expr (natRec x y a b) ρ₀) ∧
      ρ'.lookup x = some (.exp (M.den ρ₀' (natRec x y a b))) ∧ NatRecOk θ O₀ R₀ x y a b ∧
      EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀' ∧ x ∈ O ∧ x ∈ R) ∨
    (∃ d ρ₀, ((ρ.lookup x <|> Δ.lookup x) = some (.expr d ρ₀) ∨ ∃ ps, (ρ.lookup x <|> Δ.lookup x) = some (.op ps d ρ₀)) ∧
      (x ∈ O → ∃ ps, ps ≠ [] ∧ (ρ.lookup x <|> Δ.lookup x) = some (.op ps d ρ₀)) ∧ x ∈ R) := by
  induction hr with
  | @nil Δ' OD RD hD =>
    show (Δ.lookup x = none ∧ _) ∨ (∃ v u, Δ.lookup x = _ ∧ _) ∨ (∃ O₀ R₀ d ρ₀ ρ₀', Δ.lookup x = _ ∧ _) ∨
      (∃ ps d ρ₀ G, Δ.lookup x = _ ∧ _) ∨ (∃ O₀ R₀ d ρ₀ ρ₀', Δ.lookup x = _ ∧ _) ∨
      (∃ L F ρ₀, Δ.lookup x = _ ∧ _) ∨ (∃ O₀ R₀ y a b ρ₀ ρ₀', Δ.lookup x = _ ∧ _) ∨ (∃ d ρ₀, _ ∧ _)
    rw [DefsRep.eq_1] at hD
    rcases hD.2.2 x hx with h0 | ⟨v, u, h1, h2, r, hR⟩ | ⟨d, h1, h2, cd, hR⟩ |
      ⟨ps, d, G, h1, h2, hG, h3, h4, hpR, hfo, h5, h6⟩ | ⟨d, h1, h2, cd, h3, hR⟩ | ⟨y, a, b, h1, h2, hn, h3, hR⟩ |
      ⟨d, h1, h3, hR⟩
    · exact .inl h0
    · exact .inr (.inl ⟨v, u, h1, h2, r, hR⟩)
    · exact .inr (.inr (.inl ⟨OD, RD, d, [], Δ', h1, h2, cd, .nil (by rw [DefsRep.eq_1]; exact hD), hR⟩))
    · exact .inr (.inr (.inr (.inl ⟨ps, d, [], _, h1, h2,
        ⟨OD, RD, θ x, θ x, Δ', h3, h4, hpR, fun _ h => ⟨h, h⟩, hfo, hG.imp (fun hG as _ => hG as) fun hG => ⟨rfl, hG⟩, h5,
          .nil (by rw [DefsRep.eq_1]; exact hD)⟩, h6⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨OD, RD, d, [], Δ', h1, h2, cd, .nil (by rw [DefsRep.eq_1]; exact hD), h3, hR⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨OD, RD, y, a, b, [], Δ', h1, h2, hn, .nil (by rw [DefsRep.eq_1]; exact hD), h3, hR⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨d, [], h1, h3, hR⟩))))))
  | @val O R y v u ρ ρ' _ hR r _ ih =>
    simp only [List.lookup]
    by_cases e : x = y
    · subst e; exact .inr (.inl ⟨v, u, by simp, by simp, r, hR⟩)
    · have : (x == y) = false := by simp [e]
      simp only [this]; exact ih
  | @expr O R O₀ R₀ y d ρ₀ ρ₀' ρ ρ' _ hR cd r0 _ _ ih =>
    simp only [List.lookup]
    by_cases e : x = y
    · subst e; exact .inr (.inr (.inl ⟨O₀, R₀, d, ρ₀, ρ₀', by simp, by simp, cd, r0, hR⟩))
    · have : (x == y) = false := by simp [e]
      simp only [this]; exact ih
  | @op O R O₀ R₀ y ps ks kf d ρ₀ ρ₀' ρ ρ' G _ hps hp hpR hks hfo hG cd r0 _ _ ih =>
    simp only [List.lookup]
    by_cases e : x = y
    · subst e
      exact .inr (.inr (.inr (.inl ⟨ps, d, ρ₀, G, by simp, by simp,
        ⟨O₀, R₀, ks, kf, ρ₀', hps, hp, hpR, hks, hfo, hG, cd, r0⟩, .head _⟩)))
    · have : (x == y) = false := by simp [e]
      simp only [this]
      rcases ih with ⟨h1, h2, h3⟩ | ih | ih | ⟨ps', d', ρ₁, G', h1, h2, h3, h8⟩ |
        ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨L, F, ρ₁, h1, h2, h2', h3, h4, h5, h6⟩ |
        ⟨O₁, R₁, y₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨d₁, ρ₂, j1, j2, j3⟩
      · exact .inl ⟨h1, h2, by simp [e, h3]⟩
      · exact .inr (.inl ih)
      · exact .inr (.inr (.inl ih))
      · exact .inr (.inr (.inr (.inl ⟨ps', d', ρ₁, G', h1, h2, h3, .tail _ h8⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, h6⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨L, F, ρ₁, h1, h2, h2', h3, h4, .tail _ h5, h6⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, y₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, h6⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨d₁, ρ₂, j1, fun hm => j2 (by simpa [e] using hm), j3⟩))))))
  | @setExpr O R O₀ R₀ y d ρ₀ ρ₀' ρ ρ' _ hR cd r0 _ _ ih =>
    simp only [List.lookup]
    by_cases e : x = y
    · subst e; exact .inr (.inr (.inr (.inr (.inl ⟨O₀, R₀, d, ρ₀, ρ₀', by simp, by simp, cd, r0, .head _, hR⟩))))
    · have : (x == y) = false := by simp [e]
      simp only [this]
      rcases ih with ⟨h1, h2, h3⟩ | ih | ih | ⟨ps', d', ρ₁, G', h1, h2, h3, h8⟩ |
        ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨L, F, ρ₁, h1, h2, h2', h3, h4, h5, h6⟩ |
        ⟨O₁, R₁, y₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨d₁, ρ₂, j1, j2, j3⟩
      · exact .inl ⟨h1, h2, by simp [e, h3]⟩
      · exact .inr (.inl ih)
      · exact .inr (.inr (.inl ih))
      · exact .inr (.inr (.inr (.inl ⟨ps', d', ρ₁, G', h1, h2, h3, .tail _ h8⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, h6⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨L, F, ρ₁, h1, h2, h2', h3, h4, .tail _ h5, h6⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, y₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, h6⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨d₁, ρ₂, j1, fun hm => j2 (by simpa [e] using hm), j3⟩))))))
  | self _ ih =>
    have : (x == "$self") = false := by simp; rintro rfl; exact hx (by simp [reserved])
    simp only [List.lookup, this]; exact ih
  | @fcn O R f L F ρ₀ ρ ρ' _ hL hc hF _ ih =>
    simp only [List.lookup]
    by_cases e : x = f
    · subst e; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨L, F, ρ₀, by simp, hL, hc, by simp, hF, .head _, .head _⟩)))))
    · have : (x == f) = false := by simp [e]
      simp only [this]
      rcases ih with ⟨h1, h2, h3⟩ | ⟨v, u, h1, h2, h3, h4⟩ | ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5⟩ |
        ⟨ps', d', ρ₁, G', h1, h2, h3, h8⟩ |
        ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨L', F', ρ₁, h1, h2, h2', h3, h4, h5, h6⟩ |
        ⟨O₁, R₁, y₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨d₁, ρ₂, j1, j2, j3⟩
      · exact .inl ⟨h1, h2, by simp [e, h3]⟩
      · exact .inr (.inl ⟨v, u, h1, h2, h3, by simp [e, h4]⟩)
      · exact .inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, by simp [e, h5]⟩))
      · exact .inr (.inr (.inr (.inl ⟨ps', d', ρ₁, G', h1, h2, h3, .tail _ h8⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, by simp [e, h6]⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨L', F', ρ₁, h1, h2, h2', h3, h4, .tail _ h5, .tail _ h6⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, y₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, .tail _ h6⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨d₁, ρ₂, j1, fun hm => j2 (by simpa [e] using hm), .tail _ j3⟩))))))
  | @recNat O R O₀ R₀ f y a b ρ₀ ρ₀' ρ ρ' hn r0 _ _ ih =>
    simp only [List.lookup]
    by_cases e : x = f
    · subst e; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨O₀, R₀, y, a, b, ρ₀, ρ₀', by simp, by simp, hn, r0, .head _, .head _⟩))))))
    · have : (x == f) = false := by simp [e]
      simp only [this]
      rcases ih with ⟨h1, h2, h3⟩ | ⟨v, u, h1, h2, h3, h4⟩ | ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5⟩ |
        ⟨ps', d', ρ₁, G', h1, h2, h3, h8⟩ |
        ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨L', F', ρ₁, h1, h2, h2', h3, h4, h5, h6⟩ |
        ⟨O₁, R₁, y₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨d₁, ρ₂, j1, j2, j3⟩
      · exact .inl ⟨h1, h2, by simp [e, h3]⟩
      · exact .inr (.inl ⟨v, u, h1, h2, h3, by simp [e, h4]⟩)
      · exact .inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, by simp [e, h5]⟩))
      · exact .inr (.inr (.inr (.inl ⟨ps', d', ρ₁, G', h1, h2, h3, .tail _ h8⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, by simp [e, h6]⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨L', F', ρ₁, h1, h2, h2', h3, h4, .tail _ h5, .tail _ h6⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, y₁, a₁, b₁, ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, .tail _ h6⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨d₁, ρ₂, j1, fun hm => j2 (by simpa [e] using hm), .tail _ j3⟩))))))

omit h in

theorem EnvRep.lookup_prelude {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    {o : _root_.String} (ho : o ∈ reserved) (hs : o ≠ "$self") :
    (ρ.lookup o <|> Δ.lookup o) = none ∧ ρ'.lookup o = M.preludeScope.lookup o := by
  induction hr with
  | nil hD => rw [DefsRep.eq_1] at hD; exact hD.1 o ho
  | @val _ _ y v u ρ ρ' hy _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih
  | @expr _ _ _ _ y d ρ₀ ρ₀' ρ ρ' hy _ _ _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih
  | @op _ _ _ _ y _ _ _ _ _ _ _ _ _ hy _ _ _ _ _ _ _ _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih
  | @setExpr _ _ _ _ y _ _ _ _ _ hy _ _ _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih
  | self _ ih =>
    have : (o == "$self") = false := by simpa using hs
    simp only [List.lookup, this]; exact ih
  | @fcn _ _ y _ _ _ _ _ hy _ _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih
  | @recNat _ _ _ _ y _ _ _ _ _ _ _ hn _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hn.hf ho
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
theorem EnvRep.ops {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') : ∀ x ∈ O, x ∉ reserved := by
  induction hr with
  | nil hD => rw [DefsRep.eq_1] at hD; exact hD.2.1
  | val _ _ _ _ ih => exact ih
  | expr _ _ _ _ _ _ ih => exact ih
  | op hx _ _ _ _ _ _ _ _ _ _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact ih y hy
  | setExpr hx _ _ _ _ _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact ih y hy
  | self _ ih => exact ih
  | fcn hx _ _ _ _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact ih y hy
  | recNat hn _ _ _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hn.hf
    · exact ih y hy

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
theorem Core.natIf {O R} {x : _root_.String} {a b : Expr} (c : Core θ O R (natIf x a b)) (hO : "IF" ∉ O) :
    Core θ O R a ∧ Core θ O R b := by
  unfold Model.natIf at c
  generalize he : Expr.op "IF" [.op "=" [.name x, .int 0], a, b] = e at c
  cases c with
  | op _ hargs => cases he; exact ⟨hargs a (by simp), hargs b (by simp)⟩
  | call ho _ => cases he; exact absurd ho hO
  | pre ho _ => cases he; simp [preOps] at ho
  | _ => simp_all

omit h in
theorem ne_of_reserved {y z : _root_.String} (hy : y ∉ reserved) (hz : z ∈ reserved) : y ≠ z := by
  rintro rfl; exact hy hz

/-- Scopes alike but at `f`, a function in each, and at `$self`; where
`k`, the two functions alike at `x - 1`. -/
structure PredAgree (M : Model U) (k : Bool) (f x : _root_.String) (ρ ρ' : Scope U) : Prop where
  hf : f ∉ reserved
  hx : x ∉ reserved
  other : ∀ y, y ≠ f → y ≠ "$self" → ρ.lookup y = ρ'.lookup y
  app : ρ.lookup "app" = none
  sub : ρ.lookup "-" = none
  fcn : ∃ F F' : U, ρ.lookup f = some (.exp fun _ => F) ∧ ρ'.lookup f = some (.exp fun _ => F') ∧
    (k = true → x ≠ f ∧ ∃ u, ρ.lookup x = some (.exp fun _ => u) ∧
      M.fapply F (M.subint u (M.ofInt 1)) = M.fapply F' (M.subint u (M.ofInt 1)))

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
theorem den_pred_app {f x} {ρ ρ' : Scope U} (a : PredAgree M true f x ρ ρ') :
    M.den ρ (.op "app" [.name f, .op "-" [.name x, .int 1]]) = M.den ρ' (.op "app" [.name f, .op "-" [.name x, .int 1]]) := by
  obtain ⟨hf, hx, ho, ha, hm, F, F', l1, l2, hk⟩ := a
  obtain ⟨hxf, u, lu, hu⟩ := hk rfl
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
  exact hu

omit h in
theorem den_pred_op {k f x} {ρ ρ' : Scope U} {o : _root_.String} {args : List Expr} (a : PredAgree M k f x ρ ρ')
    (hp : PredOnly f x k (.op o args))
    (hd : (∀ e ∈ args, PredOnly f x k e) → ∀ e ∈ args, M.den ρ e = M.den ρ' e)
    (hn : ∀ e ∈ args, ∀ ps b, e ≠ .lambda ps b) : M.den ρ (.op o args) = M.den ρ' (.op o args) := by
  cases hp with
  | pred => exact den_pred_app a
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
  | @Core.call _ O _ o args _ hargs hlam hk _ _ =>
    cases hp with
    | pred => exact den_pred_app a
    | op ho hs hpa =>
      refine den_op_congr_lam (a.other o ho hs)
        (fun g hg => by cases hpa _ hg with | name h1 h2 => exact a.other g h1 h2) (fun e he => ?_)
        (fun qs b hm es => ?_)
      · cases hla : opArgLike O e
        · exact den_pred (hargs e he hla) (hpa e he) a
        · cases e with
          | lambda => simp only [den]
          | name g => cases hpa _ he with | name h1 h2 => rw [den, den, a.other g h1 h2]
          | _ => simp [opArgLike] at hla
      · cases hpa _ hm with
        | lambda hfq hxq hb =>
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
          have hq := (hk j _ hj rfl).2.2
          exact den_pred (hlam _ hm qs b rfl) hb (a.append qs (es.map .exp) (fun q hq' => (hq q hq').1) hfq hxq)
  | .prime ce | .unchanged ce => exact den_pred_op1 a hp (fun h' => den_pred ce h' a) ce.not_lambda
  | .boxAct ca cv | .angleAct ca cv =>
    exact den_pred_op2 a hp (fun h' => den_pred ca h' a) (fun h' => den_pred cv h' a) ca.not_lambda cv.not_lambda
  | .boxSet ca _ | .angleSet ca _ =>
    exact den_pred_op2 a hp (fun h' => den_pred ca h' a)
      (fun h' => by cases h' with | name h1 h2 => rw [den, den, a.other _ h1 h2]) ca.not_lambda (by simp)
  | .memSet _ ca cs =>
    exact den_pred_op2 a hp (fun h' => den_pred ca h' a) (fun h' => den_pred_set cs h' a) ca.not_lambda cs.not_lambda
  | .preSet _ cs => exact den_pred_op1 a hp (fun h' => den_pred_set cs h' a) cs.not_lambda
  | .subSet ca cs | .eqSet _ ca cs =>
    exact den_pred_op2 a hp (fun h' => den_pred_set ca h' a) (fun h' => den_pred_set cs h' a) ca.not_lambda cs.not_lambda
  | .appSelf _ _ ca =>
    exact den_pred_op2 a hp (fun h' => by cases h' with | name h1 h2 => rw [den, den, a.other _ h1 h2])
      (fun h' => den_pred ca h' a) nofun ca.not_lambda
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
  | @Core.fcnX _ _ _ y Ss body hy _ cs cb =>
    cases hp with
    | bind h1 h2 hs hb =>
      have hS := den_pred_op a hs (fun hps e he => den_pred (cs e he) (hps e he) a) fun e he => (cs e he).not_lambda
      have hB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ) body = M.den ((y, .exp fun _ => u) :: ρ') body :=
        fun u => den_pred cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
      conv => lhs; rw [den]
      conv => rhs; rw [den]
      simp only [hS, hB]
  | @Core.letIn _ _ _ y d body hy _ cd cb =>
    cases hp with
    | letIn h1 h2 _ _ hd hb =>
      rw [den, den]; simp only [List.isEmpty_nil, ↓reduceIte]
      rw [den_pred cd hd a]
      exact den_pred cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
  | @Core.letSet _ _ _ y d body hy _ cd cb =>
    cases hp with
    | letIn h1 h2 _ _ hd hb =>
      rw [den, den]; simp only [List.isEmpty_nil, ↓reduceIte]
      rw [den_pred_set cd hd a]
      exact den_pred cb hb (a.cons _ h1 h2 (nr hy).1 (nr hy).2)
  | @Core.letOp _ _ _ y ps d body hy hps hpr _ _ cd cb =>
    cases hp with
    | letIn h1 h2 hfp hxp hd hb =>
      rw [den, den]; simp only [List.isEmpty_iff, hps, ↓reduceIte]
      have hF : ∀ as, M.den (M.bindParams ps as ++ ρ) d = M.den (M.bindParams ps as ++ ρ') d := fun as =>
        den_pred cd hd (a.append ps as hpr hfp hxp)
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
  | @Core.recfcn _ _ _ y g s b hy _ hg cs cb =>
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
  | @Core.recfcnSet _ _ _ y g s b hy _ hg cs _ cb =>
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
  | @Core.letRecNat _ _ _ g y a' b' body hg hy _ _ cI _ _ cb =>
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
            (.letIn g [] (.name "$self") (natIf y a' b')) =
            M.den ((g, .exp fun _ => F) :: (y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ₀) (natIf y a' b') :=
          fun F u ρ₀ => by rw [den]; simp [den, List.lookup, hsy]
        have hB : ∀ (F u : U), M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ)
            (.letIn g [] (.name "$self") (natIf y a' b')) = M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ')
            (.letIn g [] (.name "$self") (natIf y a' b')) := fun F u => by
          rw [hL, hL]
          exact den_pred cI hI (((a.cons _ (ne_of_reserved a.hf (by simp [reserved])).symm
            (ne_of_reserved a.hx (by simp [reserved])).symm (by decide) (by decide)).cons _ h1' h2' (nr hy).1 (nr hy).2).cons
            _ h3' h4' (nr hg).1 (nr hg).2)
        have hD : M.den ρ (natRec g y a' b') = M.den ρ' (natRec g y a' b') := by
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
  | @SetE.letIn _ _ _ y d body hy _ cd cb =>
    cases hp with
    | letIn h1 h2 _ _ hd hb =>
      rw [den, den]; simp only [List.isEmpty_nil, ↓reduceIte]
      rw [den_pred cd hd a]
      exact den_pred_set cb hb (a.cons _ h1 h2 (ne_of_reserved hy (reserved_of_core (by simp [coreOps]))) (ne_of_reserved hy (reserved_of_core (by simp [coreOps]))))
  | @SetE.letSet _ _ _ y d body hy _ cd cb =>
    cases hp with
    | letIn h1 h2 _ _ hd hb =>
      rw [den, den]; simp only [List.isEmpty_nil, ↓reduceIte]
      rw [den_pred_set cd hd a]
      exact den_pred_set cb hb (a.cons _ h1 h2 (ne_of_reserved hy (reserved_of_core (by simp [coreOps]))) (ne_of_reserved hy (reserved_of_core (by simp [coreOps]))))
  | @SetE.letOp _ _ _ y ps d body hy hps hpr _ _ cd cb =>
    cases hp with
    | letIn h1 h2 hfp hxp hd hb =>
      rw [den, den]; simp only [List.isEmpty_iff, hps, ↓reduceIte]
      have hF : ∀ as, M.den (M.bindParams ps as ++ ρ) d = M.den (M.bindParams ps as ++ ρ') d := fun as =>
        den_pred cd hd (a.append ps as hpr hfp hxp)
      simp only [hF]
      exact den_pred_set cb hb (a.cons _ h1 h2 (ne_of_reserved hy (reserved_of_core (by simp [coreOps]))) (ne_of_reserved hy (reserved_of_core (by simp [coreOps]))))
  | .unionEnum cbs =>
    refine den_pred_op1 a hp (fun h' => ?_) nofun
    exact den_pred_op a h' (fun hps e he => den_pred_set (cbs e he) (hps e he) a) fun e he => (cbs e he).not_lambda
  | .unionSet ca => exact den_pred_op1 a hp (fun h' => den_pred_set ca h' a) ca.not_lambda
  | @SetE.call _ O _ o args _ hargs hlam hk _ =>
    cases hp with
    | pred => exact den_pred_app a
    | op ho hs hpa =>
      refine den_op_congr_lam (a.other o ho hs)
        (fun g hg => by cases hpa _ hg with | name h1 h2 => exact a.other g h1 h2) (fun e he => ?_)
        (fun qs b hm es => ?_)
      · cases hla : opArgLike O e
        · exact den_pred (hargs e he hla) (hpa e he) a
        · cases e with
          | lambda => simp only [den]
          | name g => cases hpa _ he with | name h1 h2 => rw [den, den, a.other g h1 h2]
          | _ => simp [opArgLike] at hla
      · cases hpa _ hm with
        | lambda hfq hxq hb =>
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
          have hq := (hk j _ hj rfl).2.2
          exact den_pred (hlam _ hm qs b rfl) hb (a.append qs (es.map .exp) (fun q hq' => (hq q hq').1) hfq hxq)
end

omit h in
/-- Parameters bound to expressions, where the call is. -/
theorem EnvRep.zip {w N} {O R O₀ R₀ : List _root_.String} {ρ ρ₀ : Env} {ρ' ρ₀' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (r0 : EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀') :
    ∀ (ps : List _root_.String) (args : List Expr), (∀ p ∈ ps, p ∉ reserved) → (∀ p ∈ ps, p ∉ R₀) →
    (∀ a ∈ args, Core θ O R a) → EnvRep M ι θ Δ w N O₀ R₀ (ps.zip (args.map fun a => Def.expr a ρ) ++ ρ₀)
      (ps.zip (args.map fun a => Meaning.exp (M.den ρ' a)) ++ ρ₀')
  | [], _, _, _, _ => r0
  | _ :: _, [], _, _, _ => r0
  | p :: ps, a :: args, hp, hpR, ca =>
    .expr (hp p (.head _)) (hpR p (.head _)) (ca a (.head _)) hr
      (EnvRep.zip hr r0 ps args (fun q hq => hp q (.tail _ hq)) (fun q hq => hpR q (.tail _ hq))
        (fun b hb => ca b (.tail _ hb)))

omit h in
/-- An argument that is no operator's name ref passes as an expression. -/
theorem arg_expr {O' w n N O R} {ρ : Env} {ρ' : Scope U} (hw : w.defs = Δ) (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    {a : Expr} (ca : Core θ O R a) : (tie O' w n).arg ρ a = .expr a ρ := by
  cases ca with
  | @name _ _ g hgr _ hg hgR =>
    rcases hr.lookup hgr with ⟨h1, -⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
      ⟨_, _, _, _, -, -, -, hx⟩ | ⟨_, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, _, -, -, -, -, -, hx, -⟩ |
      ⟨_, _, _, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, -, -, hx⟩
    · simp [Ctx.arg, tie_w, hw, h1]
    · simp [Ctx.arg, tie_w, hw, h1]
    · simp [Ctx.arg, tie_w, hw, h1]
    · exact absurd hx hg
    · exact absurd hx hg
    · exact absurd hx hg
    · exact absurd hx hg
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
        ⟨_, _, _, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, -, -, hx⟩
      · simp [denArgs, h2, ih]
      · simp [denArgs, h2, ih]
      · simp [denArgs, h2, ih]
      · exact absurd hx hg
      · exact absurd hx hg
      · exact absurd hx hg
      · exact absurd hx hg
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
        ⟨_, _, _, _, _, _, _, -, h2, -⟩ | ⟨_, _, -, hxO, hR⟩
      all_goals first | (rw [h2] at hf; cases hf) | skip
      · exact hps (hop g rfl ps d ρ₀ h1)
      · cases cs with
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
      ⟨_, _, _, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, -, -, hx⟩
    · simp [denArgs, h2]
    · simp [denArgs, h2]
    · simp [denArgs, h2]
    · exact absurd hx hg
    · exact absurd hx hg
    · exact absurd hx hg
    · exact absurd hx hg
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
/-- The arguments `den` gives an operator of parameter kinds `ks`, called
as the fragment does, fit them. -/
theorem fits_denArgs {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
    ∀ (ks : List Bool) (args : List Expr), (∀ a ∈ args, opArgLike O a = false → Core θ O R a) →
    (∀ j a, args[j]? = some a → opArgLike O a = true → ks.getD j false = true) → Fits ks (M.denArgs ρ' args)
  | _, [], _, _ => fun j b hb => by simp [denArgs] at hb
  | ks, a :: args, ca, hk => by
    cases hla : opArgLike O a
    · rw [denArgs_cons_core hr (ca a (.head _) hla)]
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
    ∀ (ps : List _root_.String) (ks : List Bool) (args : List Expr), ps.length = args.length →
    (∀ p ∈ ps, p ∉ reserved) → (∀ p ∈ ps, p ∉ R₀) → (∀ p ∈ opsIn ps ks, ∀ j, kindAt θ p j = false) →
    (∀ a ∈ args, opArgLike O a = false → Core θ O R a) → (∀ a ∈ args, ∀ qs b, a = .lambda qs b → Core θ O R b) →
    (∀ j a, args[j]? = some a → opArgLike O a = true → ks.getD j false = true ∧ OpArgOk θ R a) →
    EnvRep M ι θ Δ w N (opsIn ps ks ++ O₀) R₀ (ps.zip (args.map ((tie O' w n).arg ρ)) ++ ρ₀)
      (M.bindParams ps (M.denArgs ρ' args) ++ ρ₀')
  | [], _, [], _, _, _, _, _, _, _ => by simpa [opsIn, bindParams, denArgs] using r0
  | [], _, _ :: _, hl, _, _, _, _, _, _ => by simp at hl
  | _ :: _, _, [], hl, _, _, _, _, _, _ => by simp at hl
  | p :: ps, ks, a :: args, hl, hp, hpR, hfo, ca, cl, hk => by
    have ih := EnvRep.zipCall (O' := O') (n := n) hw hr r0 ps ks.tail args (by simpa using hl)
      (fun q hq => hp q (.tail _ hq)) (fun q hq => hpR q (.tail _ hq))
      (fun q hq => hfo q (by rw [opsIn_cons]; split <;> simp_all))
      (fun b hb => ca b (.tail _ hb)) (fun b hb => cl b (.tail _ hb))
      (fun j b hb h' => by rw [getD_tail]; exact hk (j + 1) b hb h')
    have hp0 := hp p (.head _)
    have hpR0 := hpR p (.head _)
    simp only [List.map_cons, List.zip_cons_cons, List.cons_append]
    rw [opsIn_cons]
    cases hla : opArgLike O a
    · have ca0 := ca a (.head _) hla
      rw [arg_expr hw hr ca0, denArgs_cons_core hr ca0, bindParams_cons_exp]
      cases ks.headD false
      · exact .expr hp0 hpR0 ca0 hr ih
      · exact .setExpr hp0 hpR0 (.core ca0) hr ih
    · obtain ⟨hk0, hok⟩ := hk 0 a rfl hla
      have hk0' : ks.headD false = true := by cases ks <;> simpa using hk0
      have hfoP : ∀ j, kindAt θ p j = false := hfo p (by rw [opsIn_cons, hk0']; exact .head _)
      simp only [hk0', ↓reduceIte, List.cons_append]
      cases a with
      | lambda qs b =>
        obtain ⟨hqs, hq⟩ := hok
        rw [arg_lambda, denArgs_cons_lambda, bindParams_cons_op]
        refine .op hp0 hqs (fun q hq' => (hq q hq').1) (fun q hq' => (hq q hq').2) (ks := []) (kf := [])
          (fun j hj => by rw [hfoP j] at hj; cases hj) (by simp [opsIn_nil]) (.inl ?_)
          (by rw [opsIn_nil]; exact .of_core (cl _ (.head _) qs b rfl)) hr ih
        intro as hf
        obtain ⟨es, rfl⟩ := fits_nil hf
        simp only [List.map_map]
        rfl
      | name g =>
        obtain ⟨hgr, hgN, hgR, hgs, hgc⟩ := hok
        have hgO : g ∈ O := by simpa [opArgLike] using hla
        rcases hr.lookup hgr with ⟨-, -, hn⟩ | ⟨v, u, h1, h2, -⟩ | ⟨_, _, d, ρ₁, ρ₁', h1, h2, -⟩ |
          ⟨ps', d', ρ₁, G', h1, h2, ⟨O₁, R₁, ks₁, kf₁, ρ₁', hps', hp', hpR', hks₁, hfo₁, hG', cd', r1⟩, -⟩ |
          ⟨_, _, d, ρ₁, ρ₁', h1, h2, -⟩ | ⟨_, _, _, -, -, -, -, -, -, hx⟩ |
          ⟨_, _, _, _, _, _, _, -, -, -, -, -, hx⟩ | ⟨_, _, -, -, hx⟩
        · exact absurd hgO hn
        · rw [arg_name_expr hw h1 (by intros; exact nofun), denArgs_cons_name_exp h2, bindParams_cons_exp]
          exact .setExpr hp0 hpR0 (.name hgr hgN hgR) hr ih
        · rw [arg_name_expr hw h1 (by intros; exact nofun), denArgs_cons_name_exp h2, bindParams_cons_exp]
          exact .setExpr hp0 hpR0 (.name hgr hgN hgR) hr ih
        · rw [arg_name_op hw h1 hps', denArgs_cons_name_op h2, bindParams_cons_op]
          -- `g` is no recursive operator (`OpArgOk`), so it satisfies its definition
          have hG'' := hG'.resolve_right fun ⟨_, ⟨hc, _⟩, _⟩ => by rw [hgc] at hc; cases hc
          refine .op hp0 hps' hp' hpR' (ks := ks₁) (kf := []) (fun j hj => by rw [hfoP j] at hj; cases hj) hfo₁
            (.inl ?_) ?_ r1 ih
          · intro as hf
            obtain ⟨es, rfl⟩ := fits_nil hf
            simp only [List.map_map]
            exact hG'' _ fun j b hb _ => by
              simp only [List.getElem?_map, Option.map_eq_some_iff] at hb
              obtain ⟨e, -, rfl⟩ := hb; exact ⟨_, rfl⟩
          · exact .of_core (cd'.core hgs)
        · rw [arg_name_expr hw h1 (by intros; exact nofun), denArgs_cons_name_exp h2, bindParams_cons_exp]
          exact .setExpr hp0 hpR0 (.name hgr hgN hgR) hr ih
        · exact absurd hx hgR
        · exact absurd hx hgR
        · exact absurd hx hgR
      | _ => simp [opArgLike] at hla

omit h in
/-- A call of an operator bound as `EnvRep` binds operators: its body,
where ref evaluates it, of the fragment, the environment ref evaluates
it in standing for the scope `den` does. -/
theorem EnvRep.callBound {O' w n N O R o} {args : List Expr} {ρ : Env} {ρ' : Scope U} (hw : w.defs = Δ)
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hargs : ∀ a ∈ args, opArgLike O a = false → Core θ O R a)
    (hlam : ∀ a ∈ args, ∀ ps b, a = .lambda ps b → Core θ O R b)
    (hk : ∀ j a, args[j]? = some a → opArgLike O a = true → kindAt θ o j = true ∧ OpArgOk θ R a)
    {ps d ρ₀ G} (h2 : ρ'.lookup o = some (.op G)) (hb : OpBound M ι θ Δ w N o ps d ρ₀ G)
    (hl : ps.length = args.length) :
    ∃ O₁ R₁ σ', OpBody θ o O₁ R₁ d ∧ EnvRep M ι θ Δ w N O₁ R₁ (ps.zip (args.map ((tie O' w n).arg ρ)) ++ ρ₀) σ' ∧
      (M.den ρ' (.op o args) = M.den σ' d ∨
        (ρ₀ = [] ∧ (θ.recs o = true ∧ cyclic? Δ o = true) ∧
          ∃ (i : _root_.Nat) (T : (_root_.Nat × List (Arg U) × Moment U → U) → _root_.Nat × List (Arg U) × Moment U → U) (H : _root_.Nat × List (Arg U) × Moment U → U),
          (∀ m, M.den ρ' (.op o args) m = H (i, M.denArgs ρ' args, m)) ∧
          (∀ b v, fixedAt T N b = some v → H b = v) ∧
          ∀ j, j < N → ∀ H' : _root_.Nat × List (Arg U) × Moment U → U, (∀ b v, fixedAt T j b = some v → H' b = v) →
            ∃ σ'', EnvRep M ι θ Δ w j O₁ R₁ (ps.zip (args.map ((tie O' w n).arg ρ)) ++ ρ₀) σ'' ∧
              ∀ m, M.den σ'' d m = T H' (i, M.denArgs ρ' args, m))) := by
  obtain ⟨O₀, R₀, ks, kf, ρ₀', -, hp, hpR, hks, hfo, hG, cd, r0⟩ := hb
  have hk' : ∀ j a, args[j]? = some a → opArgLike O a = true →
      (ks.getD j false = true ∧ kf.getD j false = true) ∧ OpArgOk θ R a :=
    fun j a h1 h2 => by have := hk j a h1 h2; exact ⟨hks j this.1, this.2⟩
  refine ⟨_, _, _, cd, hr.zipCall hw r0 ps ks args hl hp hpR hfo hargs hlam
    (fun j a h1 h2 => ⟨(hk' j a h1 h2).1.1, (hk' j a h1 h2).2⟩), ?_⟩
  rcases hG with hG | ⟨rfl, hrc, i, T, H, hGH, hT, hf, hv⟩
  · refine .inl ?_
    rw [den, h2]
    exact hG _ (fits_denArgs hr kf args hargs fun j a h1 h2 => (hk' j a h1 h2).1.2)
  · refine .inr ⟨rfl, hrc, i, T, H, fun m => by rw [den, h2]; exact hGH (_, m), hf, fun j hj G' hG' => ?_⟩
    obtain ⟨Δ'', hD, e⟩ := hv j hj G' hG'
    exact ⟨_, (hr.mono (Nat.le_of_lt hj)).zipCall hw (.nil hD) ps ks args hl hp hpR hfo hargs hlam
      (fun j a h1 h2 => ⟨(hk' j a h1 h2).1.1, (hk' j a h1 h2).2⟩),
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
        ⟨_, _, _, _, _, _, _, -, -, -, -, hx', -⟩ | ⟨_, _, -, -, hJ⟩
      rotate_left 6
      · exact absurd hx' hxO
      · exact absurd hJ hxR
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
    | @call _ _ o args ho hargs hlam hka hoR hos =>
      rcases hr.lookup (hr.ops o ho) with ⟨-, -, hn⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
        ⟨ps, d, ρ₀, G, h1, h2, hb, -⟩ | ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ |
        ⟨_, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, -, -, hJ⟩
      rotate_left 4
      · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
      · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
      · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
      · exact absurd hJ hoR
      · exact absurd ho hn
      · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
      · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
      · simp only [Ctx.constLevel, lookup_eq, hw, h1, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
        obtain ⟨_, _, _, cd, r1, e⟩ := hr.callBound (O' := Oracle.exec) (n := k) hw hargs hlam hka h2 hb hk.1.1.1
        rcases e with e | ⟨-, ⟨-, hc⟩, -⟩
        · rw [e]
          exact const_den n r1 (cd.core hos) hk.1.2 m₁ m₂
        · -- a recursive operator's call is not of constant level
          rw [tie_w, hw, hc] at hk; cases hk.2
    | prime =>
      obtain ⟨l1, -⟩ := hr.lookup_op (show "'" ∈ reserved by simp [reserved]) (by decide) (by decide)
      simp [Ctx.constLevel, lookup_eq, hw, l1, Ctx.strictOps] at hk
    | unchanged =>
      obtain ⟨l1, -⟩ := hr.lookup_op (show "UNCHANGED" ∈ reserved by simp [reserved]) (by decide) (by decide)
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
    | @appSelf _ _ f a hfO hfR ca =>
      have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
      simp only [Ctx.constLevel, lookup_eq, hw, l1, Bool.and_eq_true, List.all_eq_true] at hk
      rw [den_coreOp (by decide) l2, den_coreOp (by decide) l2]
      simp only [List.map_cons, List.map_nil]
      rw [const_den n hr ca (hk.2 a (by simp)) m₁ m₂]
      rcases hr.lookup (hr.ops f hfO) with ⟨-, -, hn⟩ | ⟨_, _, -, -, -, hR⟩ | ⟨_, _, _, _, _, -, -, -, -, hR⟩ |
        ⟨_, _, _, _, -, h2, -⟩ | ⟨_, _, _, _, _, -, -, -, -, -, hR⟩ | ⟨_, _, _, -, -, -, h2, -⟩ |
        ⟨_, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, -, hJ, -⟩
      rotate_left 7
      · obtain ⟨ps, hps, h1⟩ := hJ hfO
        have := hk.2 (.name f) (by simp)
        cases ps with
        | nil => exact absurd rfl hps
        | cons =>
          cases n with
          | zero => simp [Ctx.constLevel] at this
          | succ n' => simp [Ctx.constLevel, lookup_eq, hw, h1] at this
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
    | appMap =>
      obtain ⟨l1, -⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
      cases n <;> simp [Ctx.constLevel, lookup_eq, hw, l1] at hk
    | _ => simp [Ctx.constLevel] at hk
termination_by (n, 0)

/-- So does a set expression. -/
theorem const_den_set {k : _root_.Nat} (n : _root_.Nat) {N O R ρ ρ' S} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (cs : SetE θ O R S) (hk : (tie Oracle.exec w k).constLevel n ρ S = true) (m₁ m₂ : Moment U) : M.den ρ' S m₁ = M.den ρ' S m₂ := by
  match n, hk, cs with
  | n, hk, .core ce => exact const_den n hr ce hk m₁ m₂
  | 0, hk, _ => simp [Ctx.constLevel] at hk
  | n + 1, hk, .name hxr hx' hxR =>
    rcases hr.lookup hxr with ⟨h1, h2, -⟩ | ⟨v, u, h1, h2, -⟩ | ⟨O₀, R₀, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ |
      ⟨ps, _, _, _, h1, -, ⟨_, _, _, _, _, hps, -⟩, -⟩ | ⟨O₀, R₀, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ | ⟨_, _, _, -, -, -, -, -, -, hR⟩ |
      ⟨_, _, _, _, _, _, _, -, -, -, -, -, hR⟩ | ⟨_, _, -, -, hR⟩
    rotate_left 7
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
    · exact absurd hR hxR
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
  | n + 1, hk, .mapApp .. =>
    obtain ⟨l1, -⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    cases n <;> simp [Ctx.constLevel, lookup_eq, hw, l1] at hk
  | n + 1, hk, .recApp .. =>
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
  | n + 1, hk, .filter .. => simp [Ctx.constLevel] at hk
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
  | n + 1, hk, .call ho hargs hlam hka hoR =>
    rcases hr.lookup (hr.ops _ ho) with ⟨-, -, hn⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
      ⟨ps, d, ρ₀, G, h1, h2, hb, -⟩ | ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ |
      ⟨_, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, -, -, hJ⟩
    rotate_left 4
    · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
    · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
    · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
    · exact absurd hJ hoR
    · exact absurd ho hn
    · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
    · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
    · simp only [Ctx.constLevel, lookup_eq, hw, h1, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
      obtain ⟨_, _, _, cd, r1, e⟩ := hr.callBound (O' := Oracle.exec) (n := k) hw hargs hlam hka h2 hb hk.1.1.1
      rcases e with e | ⟨-, ⟨-, hc⟩, -⟩
      · rw [e]
        exact const_den_set n r1 cd.setE hk.1.2 m₁ m₂
      · rw [tie_w, hw, hc] at hk; cases hk.2
termination_by (n, 1)
end

end

section
variable {w : World} (hι : M.Fresh ι) (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars)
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
    {f y : _root_.String} {a b : Expr} {v : Val} (e : (tie Oracle.exec w i).eval σ ρ₀ (natRec f y a b) = .ok v) :
    v = .lazy (.fcn (.lazy .nat) y (.letIn f [] (.name "$self") (natIf y a b)) ρ₀ σ) := by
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
  (hx : x ∉ reserved) (hxR : x ∉ R) (hf : f ∉ reserved) (cb : Core θ (f :: O) (f :: R) b)
include ihLow hs hr hN hx hxR hf cb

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
      refine .fcn hf (by simp [List.lookup, hsx]) (by unfold Val.canon; rfl)
        (fun k' hk' a' A' r' ca' ra' ev' => hF k' a' A' r' ca' ra' ev' (IH k' (by omega) (by omega) a' A' r' ca' ra' ev')) ?_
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
  have app := recfcn_app h ihLow hs hr hN hx hxR hf cb (S := .set l)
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
/-- `f[x \in Nat] == IF x = 0 THEN a ELSE b`, `f` applied in `a` nowhere
and in `b` only at `x - 1`: where ref applies the function it keeps
unevaluated, it gives what the function `CHOOSE` picks gives, as that
function satisfies the definition (`natRec_fix`, `den_pred`). -/
theorem natRec_rep {a' b' : Expr} (hb : b = natIf x a' b') (hxf : x ≠ f) (pa : PredOnly f x false a')
    (pb : PredOnly f x true b') {k : _root_.Nat} (hk : k ≤ n) {va r : Val} {A : U} (ca : Canon va)
    (ra : Rep M ι va A)
    (ev : (tie Oracle.exec w k).app (.lazy (.fcn (.lazy .nat) x (.letIn f [] (.name "$self") b) ρ σ)) va = .ok r) :
    Rep M ι r (M.fapply (M.den ρ' (natRec f x a' b') m) A) := by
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
    M.den ((x, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ') (.letIn f [] (.name "$self") (natIf x a' b')) m
  have hG : ∀ F u, G F u = M.den (sc F u) (natIf x a' b') m := fun F u => by
    simp only [G, sc]; rw [den]; simp [den, List.lookup, hsx]
  have hxf' : (x == f) = false := by simp [hxf]
  have lo : ∀ F u o, o ∈ coreOps → (sc F u).lookup o = none := fun F u o ho => by
    have h1 : (o == f) = false := by simp; rintro rfl; exact hf (reserved_of_core ho)
    have h2 : (o == x) = false := by simp; rintro rfl; exact hx (reserved_of_core ho)
    have h3 : (o == "$self") = false := by simpa using core_ne_self ho
    simp only [sc, List.lookup, h1, h2, h3]; exact (hr.lookup_core ho).2
  have hIF : ∀ F u, M.den (sc F u) (natIf x a' b') m =
      M.cond (M.eq u (M.ofInt 0)) (M.den (sc F u) a' m) (M.den (sc F u) b' m) := fun F u => by
    unfold natIf
    rw [den_coreOp (by decide) (lo F u "IF" (by decide))]
    simp only [List.map_cons, List.map_nil]
    rw [den_coreOp (by decide) (lo F u "=" (by decide))]
    simp only [List.map_cons, List.map_nil]
    have hx' : M.den (sc F u) (.name x) m = u := by simp [sc, den, List.lookup, hxf']
    rw [hx']; rfl
  have agree : ∀ (kk : Bool) (F₀ F₁ u : U), (kk = true → ∃ j : _root_.Nat, u = M.numeral (j + 1) ∧
      M.fapply F₀ (M.numeral j) = M.fapply F₁ (M.numeral j)) → PredAgree M kk f x (sc F₀ u) (sc F₁ u) := by
    intro kk F₀ F₁ u hk'
    refine ⟨hf, hx, fun y h1 h2 => ?_, lo _ _ _ (by decide), lo _ _ _ (by decide),
      F₀, F₁, by simp [sc, List.lookup], by simp [sc, List.lookup], fun e => ?_⟩
    · have e1 : (y == f) = false := by simp [h1]
      have e2 : (y == "$self") = false := by simp [h2]
      simp only [sc, List.lookup, e1, e2]
    · obtain ⟨j, rfl, hj⟩ := hk' e
      refine ⟨hxf, M.numeral (j + 1), by simp [sc, List.lookup, hxf'], ?_⟩
      rw [show M.numeral (j + 1) = M.ofInt ((j : _root_.Int) + 1) from rfl, subint_ofInt h,
        show (j : _root_.Int) + 1 - 1 = j by omega]; exact hj
  have h0 : ∀ F₀ F₁, G F₀ (M.numeral 0) = G F₁ (M.numeral 0) := fun F₀ F₁ => by
    have h00 : M.holds (M.eq (M.numeral 0) (M.ofInt 0)) := holds_eq.2 rfl
    rw [hG, hG, hIF, hIF, cond_pos h00, cond_pos h00]
    exact congrFun (den_pred ca' pa (agree false F₀ F₁ _ nofun)) m
  have hsucc : ∀ F₀ F₁ (j : _root_.Nat), M.fapply F₀ (M.numeral j) = M.fapply F₁ (M.numeral j) →
      G F₀ (M.numeral (j + 1)) = G F₁ (M.numeral (j + 1)) := fun F₀ F₁ j hj => by
    have hne : ¬ M.holds (M.eq (M.numeral (j + 1)) (M.ofInt 0)) := fun e =>
      Nat.succ_ne_zero j (numeral_inj h (m := 0) (holds_eq.1 e))
    rw [hG, hG, hIF, hIF, cond_neg hne, cond_neg hne]
    exact congrFun (den_pred cb' pb (agree true F₀ F₁ _ fun _ => ⟨j, rfl, hj⟩)) m
  have fix : M.Choice (fun F => M.eq F (M.Fcn M.Nat (G F))) =
      M.Fcn M.Nat (G (M.Choice fun F => M.eq F (M.Fcn M.Nat (G F)))) := natRec_fix h G h0 hsucc
  have hNat : M.den ρ' (.name "Nat") m = M.Nat := by
    rw [den, (hr.lookup_op (show "Nat" ∈ reserved by simp [reserved]) (by decide) (by decide)).2]; rfl
  have hD : M.den ρ' (natRec f x a' b') m = M.Choice fun F => M.eq F (M.Fcn M.Nat (G F)) := by
    unfold natRec; rw [den]; simp only [hNat]; rfl
  rw [hD]
  generalize M.Choice (fun F => M.eq F (M.Fcn M.Nat (G F))) = F at fix
  have hF : ∀ k a A r, Canon a → Rep M ι a A →
      (tie Oracle.exec w k).app (.lazy (.fcn (.lazy .nat) x (.letIn f [] (.name "$self") (natIf x a' b')) ρ σ)) a = .ok r →
      Rep M ι r (G F A) → Rep M ι r (M.fapply F A) := fun k a A r _ ra ek rb => by
    match k, ek with
    | 0, ek => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ek
    | j + 1, ek =>
      obtain ⟨em, -⟩ := app_lazy_ok ek
      have hA : M.holds (M.mem A M.Nat) := by rw [ra.2.2]; exact (memRep_nat h hι (K := j) j (Nat.le_refl _) a true ra.1 ra.2.1 em).1 rfl
      rw [fix, Fcn_apply h hA]; exact rb
  exact hF k va A r ca ra ev (recfcn_app h ihLow hs hr hN hx hxR hf cb F hF k hk va A r ca ra ev)

end recfcn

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
    (hf : ∀ b v, fixedAt T N b = some v → H b = v)
    (hvs : ∀ j, j < N → ∀ H' : _root_.Nat × List (Arg U) × Moment U → U, (∀ b v, fixedAt T j b = some v → H' b = v) →
      ∃ σ'', EnvRep M ι θ Δ w j O₁ R₁ env σ'' ∧ ∀ m, M.den σ'' d m = T H' (i, as, m)) :
    Rep M ι v (call m) := by
  have each : ∀ G' : _root_.Nat × List (Arg U) × Moment U → U, (∀ a v, fixedAt T n a = some v → G' a = v) →
      Rep M ι v (T G' (i, as, m)) := fun G' hG' => by
    obtain ⟨σ'', r'', e''⟩ := hvs n hN G' hG'
    rw [← e'' m]; exact ihAny n (Nat.le_refl _) σ m hs _ _ d v r'' cd ev
  have hfix : fixedAt T (n + 1) (i, as, m) = some (M.ofVal ι v) := fixedAt_of fun G' hG' => (each G' hG').2.2
  have r := each (fun a => (fixedAt T n a).getD M.default) fun a w hw => by simp [hw]
  rw [hcall m, hf _ _ (fixedAt_le hN hfix)]
  exact ⟨r.1, r.2.1, rfl⟩

omit h hι hv in
/-- The set operators', of what ref gives their arguments. -/
theorem eval_setOp {n N O R σ ρ ρ' o args v} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (ho : o ∈ setOps)
    (ev : (tie Oracle.exec w n).eval σ ρ (.op o args) = .ok v)
    (hf : ∀ a ∈ args, ∀ va, (tie Oracle.exec w n).ev σ ρ a = .ok va → (tie Oracle.exec w n).force va = pure va) :
    ρ'.lookup o = none ∧ ∃ vs, args.mapM ((tie Oracle.exec w n).ev σ ρ) = .ok vs ∧
      (tie Oracle.exec w n).strict o vs = .ok v := by
  have ⟨l1, l2⟩ := hr.lookup_op (setOp_reserved o ho).1 (setOp_reserved o ho).2 (setOp_ne_self ho)
  have hl : (tie Oracle.exec w n).lookup ρ o = none := by rw [lookup_eq, hw, l1]
  simp only [Ctx.eval] at ev
  rw [op_set _ hl ho] at ev
  have hne : o ≠ "app" := by
    simp only [setOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨l2, strictOp_vals hne ev hf⟩


theorem eval_rep {n N : _root_.Nat}
    (ihAny : ∀ N', n ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (ih : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (ihS : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → SetRep M ι w n v (M.den ρ' e m))
    (ihLow : ∀ j < n, ∀ N', j ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e → (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (ihSLow : ∀ j < n, ∀ K, j ≤ K → K ≤ N → SoundBelow M ι θ Δ w K → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    (hN : n < N)
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} {e : Expr} {v : Val} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (ce : Core θ O R e)
    (ev : (tie Oracle.exec w n).eval σ ρ e = .ok v) : Rep M ι v (M.den ρ' e m) := by
  cases ce with
  | bool b => unfold Ctx.eval at ev; cases ev; rw [den]; exact rep_bool b
  | int k => unfold Ctx.eval at ev; cases ev; rw [den]; exact rep_int k
  | str s' => unfold Ctx.eval at ev; cases ev; rw [den]; exact ⟨.str _, by rw [Wf] <;> simp, by simp⟩
  | @name _ _ x hxr hx hxO hxR =>
    simp only [Ctx.eval] at ev
    rw [lookup_eq, hw] at ev
    rcases hr.lookup hxr with ⟨h1, h2, -⟩ | ⟨v', u, h1, h2, r, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ |
      ⟨_, _, _, _, -, -, -, hx'⟩ | ⟨_, _, _, _, _, -, -, -, -, hx', -⟩ | ⟨_, _, _, -, -, -, -, -, hx', -⟩ |
      ⟨_, _, _, _, _, _, _, -, -, -, -, hx', -⟩ | ⟨_, _, -, -, hJ⟩
    rotate_left 4
    · exact absurd hx' hxO
    · exact absurd hx' hxO
    · exact absurd hx' hxO
    · exact absurd hJ hxR
    · rw [h1] at ev
      simp only [tie_w] at ev
      split at ev
      · rename_i hvx
        have hb : x ≠ "BOOLEAN" := fun e => hv _ (by simp) (e ▸ List.contains_iff_mem.1 hvx)
        have hf : M.free x m = m.cur x := by
          unfold free; split <;> simp_all
        rw [den, h2]; simp only; rw [hf]
        obtain ⟨cur, nxt, p⟩ := σ
        obtain ⟨-, hcur, -⟩ := hs
        apply hcur x v
        cases p <;> simp only [Ctx.var, St.primed, St.cur, St.nxt, Bool.false_eq_true, ↓reduceIte] at ev ⊢
        · split at ev <;> simp_all [unknown, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
        · split at ev
          · split at ev <;> simp_all [unknown, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
          · simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
      · obtain ⟨rfl, rfl⟩ := constant_ok hx ev
        rw [den, h2]; exact rep_BOOLEAN h
    · rw [h1] at ev; cases ev
      rw [den, h2]; exact r
    · rw [h1] at ev
      rw [den, h2]; exact ih σ m hs ρ₀ ρ₀' d v r0 cd ev
    · exact absurd hx' hxO
  | op ho hargs =>
    rename_i o args
    have ⟨l1, l2⟩ := hr.lookup_core ho
    generalize hc : tie Oracle.exec w n = c at ih ev
    have hl : c.lookup ρ o = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp ho l2]
    rcases op_shape c (σ := σ) (args := args) hl ho with e1 | ⟨p, a, b, rfl, rfl, e1⟩ | ⟨a, b, ho', rfl, e1⟩ | ⟨a, b, ho', rfl, e1⟩
    · rw [e1] at ev
      obtain ⟨vs, e2, e3⟩ := strictOp_ok ev
      have ⟨hg, hm⟩ := mapM_rep (g := fun a => M.den ρ' a m)
        (fun a ha v ea => ih σ m hs ρ ρ' a v hr (hargs a ha) (operand_ok_iff.1 ea)) e2
      have e4 : c.strict o vs = .ok v := by
        rcases e3 with ⟨-, e3⟩ | ⟨vs', e3, e4⟩
        · exact e3
        · rw [mapM_force c fun v hv => (hg v hv).1] at e3; cases e3; exact e4
      rw [hm]; exact strict_rep h hι hc.symm ho hg e4
    · -- IF evaluates the branch it takes
      rw [e1] at ev
      rcases eg : guard (c.ev σ ρ p) with _ | bp
      · rw [eg] at ev; cases ev
      rw [eg] at ev; simp only [bind, Except.bind] at ev
      unfold guard at eg; replace eg := soft_ok eg
      rcases ep : c.ev σ ρ p with _ | vp
      · rw [ep] at eg; cases eg
      rw [ep] at eg; simp only [bind, Except.bind] at eg
      cases asBool_ok eg
      have rp := ih σ m hs ρ ρ' p _ hr (hargs p (by simp)) ep
      show Rep M ι v (M.cond (M.den ρ' p m) (M.den ρ' a m) (M.den ρ' b m))
      rw [rp.2.2, ofVal_bool]
      cases bp
      · simp only [Bool.false_eq_true, ↓reduceIte] at ev ⊢
        rw [cond_neg not_holds_false]; exact ih σ m hs ρ ρ' b v hr (hargs b (by simp)) ev
      · simp only [↓reduceIte] at ev ⊢
        rw [cond_pos rfl]; exact ih σ m hs ρ ρ' a v hr (hargs a (by simp)) ev
    · -- `=` and `#`
      rw [e1] at ev
      split at ev
      · rename_i hs
        cases Expr.eq_of_same a hs
        cases ev
        rcases ho' with rfl | rfl
        · show Rep M ι _ (M.eq _ _); rw [M.refl]; exact rep_ofBool (by simp)
        · show Rep M ι _ (M.not (M.eq _ _)); rw [M.refl, not, cond_pos rfl]; exact rep_ofBool (by simp)
      replace ev := predicate_ok ev
      rcases bothOpen_eq (operand o (c.ev σ ρ a)) (operand o (c.ev σ ρ b))
        (fun x y => do c.strict o (← [x, y].mapM c.force)) with e2 | ⟨why, e2⟩
      · rw [e2] at ev
        rcases ea : operand o (c.ev σ ρ a) with _ | va
        · rw [ea] at ev; cases ev
        rcases eb : operand o (c.ev σ ρ b) with _ | vb
        · rw [ea, eb] at ev; cases ev
        rw [ea, eb] at ev; simp only [bind, Except.bind] at ev
        have ra := ih σ m hs ρ ρ' a va hr (hargs a (by simp)) (operand_ok_iff.1 ea)
        have rb := ih σ m hs ρ ρ' b vb hr (hargs b (by simp)) (operand_ok_iff.1 eb)
        rw [mapM_force c (by simp; exact ⟨ra.1, rb.1⟩)] at ev
        have := strict_rep h hι hc.symm ho (by simp; exact ⟨⟨ra.1, ra.2.1⟩, rb.1, rb.2.1⟩) ev
        simp only [List.map] at this ⊢; rw [ra.2.2, rb.2.2]; exact this
      · rw [e2] at ev; cases ev
    · -- `/\`, `\/`, `=>`: a side that decides one decides it
      rw [e1] at ev
      obtain ⟨r, ec, rfl⟩ := bool_map_ok ev
      have side : ∀ d ∈ [a, b], ∀ b', (c.ev σ ρ d >>= asBool) = .ok b' →
          M.den ρ' d m = if b' then M.TRUE else M.FALSE := fun d hd b' eb => by
        rcases ed : c.ev σ ρ d with _ | vd
        · rw [ed] at eb; cases eb
        rw [ed] at eb; simp only [bind, Except.bind] at eb
        cases asBool_ok eb
        rw [(ih σ m hs ρ ρ' d _ hr (hargs d hd) ed).2.2, ofVal_bool]
      simp only [List.map]
      exact rep_ofBool (connective_rep ho' (side a (by simp)) (side b (by simp)) ec)
  | bind hr1 hr2 hx hxR cs cb =>
    rename_i b x s body
    simp only [Ctx.eval] at ev
    obtain ⟨S, eS, ev⟩ := bind_ok ev
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have rS := ih σ m hs ρ ρ' s S₀ hr cs es
    rw [force_ground _ rS.1] at ef; cases ef
    exact binder_rep h hι ih hs hr hr1 hr2 hx hxR cs.not_any cb rS ev
  | select hx hxR cs cb =>
    rename_i x s body
    simp only [Ctx.eval] at ev
    obtain ⟨S, eS, ev⟩ := bind_ok ev
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have rS := ih σ m hs ρ ρ' s S₀ hr cs es
    rw [force_ground _ rS.1] at ef; cases ef
    unfold Ctx.binder at ev; simp only at ev
    obtain ⟨l, el, ev⟩ := bind_ok ev
    obtain ⟨gS, wS, eS⟩ := rS
    obtain ⟨hl, hL, hf⟩ := seqArg_rep h gS wS el
    have hB : ∀ u, Ground u → M.Wf ι u → ∀ r, (tie Oracle.exec w n).ev σ ((x, .val u) :: ρ) body = .ok r →
        Rep M ι r (M.den ((x, .exp fun _ => M.ofVal ι u) :: ρ') body m) := fun u gu wu r er =>
      ih σ m hs _ _ body r (.val hx hxR ⟨gu, wu, rfl⟩ hr) cb er
    obtain ⟨F, hF, hFs⟩ := preludeScope_select (M := M)
    obtain ⟨-, l2⟩ := hr.lookup_prelude (o := "SelectSeq") (by simp [reserved, prelude]) (by decide)
    rw [den]; simp only [l2, hF]
    rw [show F _ m = M.selectOf (M.den ρ' s m) fun u => M.den ((x, .exp fun _ => u) :: ρ') body m from
      hFs (M.den ρ' s) (fun m u => M.den ((x, .exp fun _ => u) :: ρ') body m) m, eS, selectOf_seq h hL hf]
    exact select_rep h hB hl ev
  | quant hb hx hxR cs cb =>
    rename_i b x s body
    simp only [Ctx.eval] at ev
    obtain ⟨S, eS, ev⟩ := bind_ok ev
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have rS := ihS σ m hs ρ ρ' s S₀ hr cs es
    rw [rS.force] at ef; cases ef
    have hr1 : b ≠ .recfcn := by rcases hb with rfl | rfl | rfl | rfl <;> nofun
    have hr2 : b ≠ .select := by rcases hb with rfl | rfl | rfl | rfl <;> nofun
    rcases rS with rS | ⟨⟨L, rfl⟩, -, -⟩
    · exact binder_rep h hι ih hs hr hr1 hr2 hx hxR cs.not_any cb rS ev
    · rcases hb with rfl | rfl | rfl | rfl <;> cases L <;>
        simp [Ctx.binder, Ctx.all, Ctx.any, Val.isSet, asSet, boolean, unknown, undef, throw, throwThe,
          MonadExceptOf.throw, Functor.map, Except.map, bind, Except.bind, tie_O, Oracle.exec] at ev
  | fcnX hx hxR cs cb =>
    rename_i x Ss body
    have cS : SetE θ O R (.op "\\X" Ss) := .product fun s hs => .core (cs s hs)
    simp only [Ctx.eval] at ev
    obtain ⟨S, eS, ev⟩ := bind_ok ev
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have rS := ihS σ m hs ρ ρ' _ S₀ hr cS es
    rw [rS.force] at ef; cases ef
    rcases rS with rS | ⟨⟨L, rfl⟩, -, -⟩
    · exact binder_rep h hι ih hs hr (by nofun) (by nofun) hx hxR cS.not_any cb rS ev
    · -- Of factors of the fragment, enumerated, a product is kept unevaluated only past `limit`.
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
        cases n with
        | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at es
        | succ k => exact ⟨k, rfl⟩
      change Val.canon <$> (tie Oracle.exec w k).eval σ ρ (.op "\\X" Ss) = .ok (.lazy L) at es
      rcases e0 : (tie Oracle.exec w k).eval σ ρ (.op "\\X" Ss) with _ | v₀
      · rw [e0] at es; cases es
      rw [e0] at es
      have hv₀ : v₀ = .lazy L := by
        cases v₀ <;> simp only [Functor.map, Except.map, Except.ok.injEq] at es <;> unfold Val.canon at es <;>
          first | exact es.symm ▸ rfl | cases es | (cases es; rfl)
      subst hv₀
      have rk : ∀ a ∈ Ss, ∀ va, (tie Oracle.exec w k).ev σ ρ a = .ok va → Rep M ι va (M.den ρ' a m) :=
        fun a ha va ea => ihLow k (by omega) N (by omega) σ m hs ρ ρ' a va hr (cs a ha) ea
      obtain ⟨-, vs, e2, e3⟩ := eval_setOp (n := k) hw hr (by decide) e0
        fun a ha va ea => force_ground _ (rk a ha va ea).1
      rw [strict_product] at e3
      cases product_lazy e3
      obtain ⟨hl, hv'⟩ := mapM_getElem e2
      have hg : vs.all Val.ground = true := List.all_eq_true.2 fun u hu => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        exact ground_of_Ground (rk _ (List.getElem_mem (hl ▸ hi)) _ (hv' i (hl ▸ hi))).1
      simp [Ctx.binder, hg, unknown, throw, throwThe, MonadExceptOf.throw] at ev
  | letIn hx hxR cd cb =>
    rename_i x d body
    simp only [Ctx.eval, List.isEmpty_nil, ↓reduceIte] at ev
    rw [den]; simp only [List.isEmpty_nil, ↓reduceIte]
    exact ih σ m hs _ _ body v (.expr hx hxR cd hr hr) cb ev
  | letSet hx hxR cd cb =>
    rename_i x d body
    simp only [Ctx.eval, List.isEmpty_nil, ↓reduceIte] at ev
    rw [den]; simp only [List.isEmpty_nil, ↓reduceIte]
    exact ih σ m hs _ _ body v (.setExpr hx hxR cd hr hr) cb ev
  | letRecNat hf hx hxR hxf cI pa pb cb =>
    rename_i f x a b body
    simp only [Ctx.eval, List.isEmpty_nil, ↓reduceIte] at ev
    rw [den]; simp only [List.isEmpty_nil, ↓reduceIte]
    exact ih σ m hs _ _ body v (.recNat ⟨hf, hx, hxR, hxf, cI, pa, pb⟩ hr hr) cb ev
  | record cf =>
    rename_i fs
    generalize hc : tie Oracle.exec w n = c at ih ev
    simp only [Ctx.eval] at ev
    obtain ⟨g, eg, e⟩ := bind_ok ev
    obtain ⟨vs, evs, rfl⟩ := mapM_keyed (k := fun (fe : _root_.String × Expr) => Val.str fe.1)
      (f := fun fe => part (c.ev σ ρ fe.2)) eg
    have ⟨gv, hm⟩ := mapM_rep (g := fun (fe : _root_.String × Expr) => M.den ρ' fe.2 m)
      (f := fun fe => part (c.ev σ ρ fe.2)) (fun fe hfe v' e' => ih σ m hs ρ ρ' fe.2 v' hr (cf fe hfe) (soft_ok e')) evs
    have hlen : vs.length = fs.length := by
      have := congrArg List.length hm; simp only [List.length_map] at this; omega
    have hval : ∀ i (hi : i < fs.length), M.den ρ' fs[i].2 m = M.ofVal ι (vs[i]'(hlen ▸ hi)) := fun i hi => by
      have := congrArg (·[i]?) hm; simpa [hi, hlen] using this
    let ks := fs.map fun fe => M.str fe.1
    have hkeys : ((fs.map fun fe => Val.str fe.1).zip vs).map (fun p => M.ofVal ι p.1) = ks := by
      rw [show (fun p : Val × Val => M.ofVal ι p.1) = M.ofVal ι ∘ Prod.fst from rfl, ← List.map_map,
        List.map_fst_zip (by simp [hlen])]
      simp [ks]
    have := mkFcn_rep h hι hc.symm
      (F := fun y => M.Case (M.tuple (ks.map (M.eq y))) (M.tuple ((M.denFields ρ' fs).map (· m))))
      (fun p hp => by
        obtain ⟨f, -, ef⟩ := List.mem_map.1 (List.of_mem_zip hp).1
        rw [← ef]; exact ⟨.str _, by rw [Wf] <;> simp⟩)
      (fun nd p hp => by
        rw [hkeys] at nd
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
        have hi' : i < fs.length := by simpa [hlen] using hi
        simp only [List.getElem_zip, List.getElem_map, ofVal_str]
        refine ⟨(gv _ (List.getElem_mem _)).1, (gv _ (List.getElem_mem _)).2, ?_⟩
        rw [Case_eq h (u := M.den ρ' fs[i].2 m) (by simp [ks, denFields_eq]) ⟨i, by simp [ks, hi'], by
            simp only [List.getElem_map, ks]; exact holds_eq.2 rfl⟩ (fun j hj hp => ?_), hval i hi']
        simp only [List.getElem_map, ks] at hp hj
        have := nd.eq_of_getElem_eq (i := i) (j := j) (by simp [ks, hi']) (by simpa [ks] using hj)
          (by simp only [List.getElem_map, ks]; exact holds_eq.1 hp)
        subst this
        simp only [denFields_eq, List.getElem_map])
      e
    rw [hkeys] at this
    simp only [den]; exact this
  | case cp ce co =>
    rename_i arms other
    generalize hc : tie Oracle.exec w n = c at ih ev
    simp only [Ctx.eval] at ev
    obtain ⟨gs, egs, ev⟩ := bind_ok ev
    obtain ⟨hlen, hgs⟩ := mapM_getElem egs
    have hg : ∀ i (hi : i < arms.length), M.holds (M.den ρ' arms[i].1 m) ↔ gs[i]'(hlen ▸ hi) = true :=
      fun i hi => by
        obtain ⟨r, er, eb⟩ := bind_ok (soft_ok (hgs i hi))
        cases asBool_ok eb
        exact holds_of_rep (ih σ m hs ρ ρ' _ _ hr (cp _ (List.getElem_mem hi)) er)
    have htk : ∀ e, e ∈ ((arms.zip gs).filter (·.2)).map (·.1.2) ↔
        ∃ i, ∃ hi : i < arms.length, M.holds (M.den ρ' arms[i].1 m) ∧ arms[i].2 = e := fun e => by
      simp only [List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨q, ⟨hq, hb⟩, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
        have hi' : i < arms.length := by simp at hi; omega
        simp only [List.getElem_zip] at hb ⊢
        exact ⟨i, hi', (hg i hi').2 hb, rfl⟩
      · rintro ⟨i, hi, hp, rfl⟩
        exact ⟨(arms[i], gs[i]'(hlen ▸ hi)), ⟨List.mem_iff_getElem.2 ⟨i, by simp [hi, hlen], by simp⟩,
          (hg i hi).1 hp⟩, rfl⟩
    have fin : ∀ v' (r : Rep M ι v' (M.ofVal ι v')),
        (∃ e, e ∈ ((arms.zip gs).filter (·.2)).map (·.1.2)) →
        (∀ e ∈ ((arms.zip gs).filter (·.2)).map (·.1.2), M.den ρ' e m = M.ofVal ι v') →
        Rep M ι v' (M.den ρ' (.case arms other) m) := fun v' r ⟨e, he⟩ hu => by
      obtain ⟨i, hi, hp, -⟩ := (htk e).1 he
      have hl : ((M.denArms ρ' arms).map (·.1 m)).length = ((M.denArms ρ' arms).map (·.2 m)).length := by simp
      have ht : ∃ i, ∃ hi : i < ((M.denArms ρ' arms).map (·.1 m)).length,
          M.holds ((M.denArms ρ' arms).map (·.1 m))[i] := ⟨i, by simp [denArms_eq, hi], by simpa [denArms_eq]⟩
      have hu' : ∀ j (hj : j < ((M.denArms ρ' arms).map (·.1 m)).length),
          M.holds ((M.denArms ρ' arms).map (·.1 m))[j] → ((M.denArms ρ' arms).map (·.2 m))[j]'(hl ▸ hj) =
            M.ofVal ι v' := fun j hj hq => by
        simp only [denArms_eq, List.getElem_map, List.length_map] at hq hj ⊢
        exact hu _ ((htk _).2 ⟨j, hj, hq, rfl⟩)
      refine ⟨r.1, r.2.1, ?_⟩
      cases other with
      | none => simp only [den]; exact Case_eq h hl ht hu'
      | some o => simp only [den]; exact CaseOther_eq h hl ht hu'
    split at ev
    · rename_i o heq _
      have hn : ∀ i (hi : i < arms.length), ¬ M.holds (M.den ρ' arms[i].1 m) := fun i hi hp => by
        have := (htk _).2 ⟨i, hi, hp, rfl⟩; rw [heq] at this; cases this
      have r := ih σ m hs ρ ρ' o v hr (co o rfl) ev
      refine ⟨r.1, r.2.1, ?_⟩
      simp only [den]
      rw [CaseOther_none h (by simp) (fun i hi hp => hn i (by simpa [denArms_eq] using hi)
        (by simpa [denArms_eq] using hp))]
      exact r.2.2
    · simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · rename_i e heq _
      have he : e ∈ ((arms.zip gs).filter (·.2)).map (·.1.2) := by rw [heq]; exact .head _
      obtain ⟨i, hi, -, rfl⟩ := (htk _).1 he
      have r := ih σ m hs ρ ρ' _ v hr (ce _ (List.getElem_mem hi)) ev
      exact fin v ⟨r.1, r.2.1, rfl⟩ ⟨_, he⟩ fun e' he' => by
        rw [heq] at he'; cases List.mem_singleton.1 he'; exact r.2.2
    · rename_i e es _ heq _
      obtain ⟨v₀, e0, ev⟩ := bind_ok ev
      obtain ⟨vs, evs, ev⟩ := bind_ok ev
      obtain ⟨b, eb, ev⟩ := bind_ok ev
      cases b
      · simp [unknown, throw, throwThe, MonadExceptOf.throw] at ev
      simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at ev
      subst ev
      have hm : ∀ e' ∈ ((arms.zip gs).filter (·.2)).map (·.1.2), Core θ O R e' := fun e' he' => by
        obtain ⟨i, hi, -, rfl⟩ := (htk _).1 he'
        exact ce _ (List.getElem_mem hi)
      have r := ih σ m hs ρ ρ' e v₀ hr (hm e (by rw [heq]; exact .head _)) e0
      refine fin v₀ ⟨r.1, r.2.1, rfl⟩ ⟨e, by rw [heq]; exact .head _⟩ fun e' he' => ?_
      rw [heq] at he' hm
      rcases List.mem_cons.1 he' with rfl | he'
      · exact r.2.2
      obtain ⟨hl, hv⟩ := mapM_getElem evs
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he'
      have rk := ih σ m hs ρ ρ' _ _ hr (hm _ (.tail _ (List.getElem_mem hk))) (hv k hk)
      have := allOf_true eb _ (List.mem_map_of_mem (f := c.eq v₀) (List.getElem_mem (hl ▸ hk)))
      subst hc
      rw [rk.2.2, ← (eq_sound h hι w n r.1 rk.1 r.2.1 rk.2.1 this).1 rfl]
  | except hat cf ck ce =>
    rename_i f us
    generalize hc : tie Oracle.exec w n = c at ih ev
    simp only [Ctx.eval] at ev
    obtain ⟨F, eF, ev'⟩ := bind_ok ev
    clear ev
    obtain ⟨F₀, eF₀, ef⟩ := bind_ok eF
    have rF := ih σ m hs ρ ρ' f F₀ hr cf eF₀
    rw [force_ground c rF.1] at ef; cases ef
    simp only [den, denUpdates_eq]
    clear eF eF₀
    generalize M.den ρ' f m = u at rF
    induction us generalizing F u with
    | nil => cases ev'; exact rF
    | cons q us ihu =>
      rw [List.foldlM_cons] at ev'
      obtain ⟨F', e1, ev'⟩ := bind_ok ev'
      obtain ⟨ks, eks, e1⟩ := bind_ok e1
      have ⟨gk, hk⟩ := mapM_rep (g := fun k => M.den ρ' k m) (f := c.ev σ ρ)
        (fun k hk v' e' => ih σ m hs ρ ρ' k v' hr (ck q (.head _) k hk) e') eks
      have rF' := update_rep h hι hc.symm (E := fun old => M.den (("@", .exp fun _ => old) :: ρ') q.2 m)
        (fun old u' r' r e' => ih σ m hs _ _ q.2 r (.val (by decide) hat r' hr) (ce q (.head _)) (soft_ok e'))
        ks F F' u gk rF e1
      rw [List.map_cons, List.foldl_cons, List.map_map]
      rw [← hk] at rF'
      exact ihu (fun q' hq' => ck q' (.tail _ hq')) (fun q' hq' => ce q' (.tail _ hq')) F' ev' _ rF'
  | @letOp _ _ x ps d body hx hps hp hpR hfo cd cb =>
    have hne : ps.isEmpty = false := by cases ps; exact absurd rfl hps; rfl
    simp only [Ctx.eval, hne, Bool.false_eq_true, ↓reduceIte] at ev
    rw [den]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih σ m hs _ _ body v (.op hx hps hp hpR (ks := θ x) (kf := θ x) (fun _ h => ⟨h, h⟩) hfo (.inl fun _ _ => rfl) (.of_core cd) hr hr) cb ev
  | @call _ _ o args ho hargs hlam hka hoR hos =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    simp only [Ctx.eval] at ev
    rcases hr.lookup (hr.ops o ho) with ⟨-, -, hn⟩ | ⟨v', u, h1, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, -⟩ |
      ⟨ps, d, ρ₀, G, h1, h2, hb, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, -⟩ | ⟨_, _, ρ₀, h1, -⟩ |
      ⟨_, _, y₀, a₀, b₀, ρ₀, _, h1, -⟩ | ⟨_, _, -, -, hJ⟩
    rotate_left 4
    · have hl : c.lookup ρ o = some (.expr d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · have hl : c.lookup ρ o = some (.expr (.name "$self") ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · have hl : c.lookup ρ o = some (.expr (natRec o y₀ a₀ b₀) ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · exact absurd hJ hoR
    · exact absurd ho hn
    · have hl : c.lookup ρ o = some (.val v') := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · have hl : c.lookup ρ o = some (.expr d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · have hl : c.lookup ρ o = some (.op ps d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp only at ev
      split at ev
      · simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
      rename_i hlen
      obtain ⟨_, _, _, cd, r1, e⟩ := hr.callBound (O' := Oracle.exec) (n := n) hw hargs hlam hka h2 hb
        (by simpa using hlen)
      subst hc
      rcases e with e | ⟨-, -, i, T, H, hG, hf, hv⟩
      · rw [e]
        exact ih σ m hs _ _ d v r1 (cd.core hos) ev
      · exact staged_call ihAny hN hs (cd.core hos) ev hG hf hv
  | @prime _ _ e ce =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    have l := hr.lookup_op (show "'" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : c.lookup ρ "'" = none := by rw [← hc, lookup_eq, hw, l.1]
    simp only [Ctx.eval] at ev
    rw [op_prime c hl] at ev
    obtain ⟨cur, nxt, p⟩ := σ
    obtain ⟨hp, -, hnxt⟩ := hs
    cases p
    · simp only [St.primed, St.cur, St.nxt, Bool.false_eq_true, ↓reduceIte] at ev
      rw [den, l.2]
      show Rep M ι v (M.prime (M.den ρ' e) m)
      have hmp : m.primed = false := by cases e : m.primed; rfl; exact absurd (hp e) (by simp)
      unfold prime; rw [hmp]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ih (.mk cur nxt true) { m with cur := m.nxt, primed := true } ⟨fun _ => rfl, fun x v' hx => ?_,
        fun h => by cases h⟩ ρ ρ' e v hr ce ev
      simp only [↓reduceIte, Option.bind_eq_some_iff] at hx
      obtain ⟨t, ht, hx⟩ := hx
      exact hnxt rfl t ht x v' hx
    · simp [St.primed, undef, throw, throwThe, MonadExceptOf.throw] at ev
  | @unchanged _ _ e ce =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "UNCHANGED" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : c.lookup ρ "UNCHANGED" = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [op_unchanged c hl] at ev
    obtain ⟨b, eb, rfl⟩ := bool_map_ok ev
    rw [den, l2]
    subst hc
    exact unchanged_rep h hι hw hs hr ce (fun σ' m' hs' v' e' => ih σ' m' hs' ρ ρ' e v' hr ce e') eb
  | @boxAct _ _ a u ca cu =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "[A]_" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : c.lookup ρ "[A]_" = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [op_boxAct c hl] at ev
    obtain ⟨b, eb, rfl⟩ := bool_map_ok ev
    rw [den, l2]
    show Rep M ι _ (M.disj (M.den ρ' a m) (M.eq (M.prime (M.den ρ' u) m) (M.den ρ' u m)))
    subst hc
    refine rep_ofBool (connective_rep (o := "\\/") (.inr (.inl rfl)) (fun b' eb' => ?_) (fun b' eb' => ?_) eb)
    · obtain ⟨va, ea, eb'⟩ := bind_ok eb'
      rw [(ih σ m hs ρ ρ' a va hr ca ea).2.2]; exact asBool_rep b' eb'
    · have r := unchanged_rep h hι hw hs hr cu (fun σ' m' hs' v' e' => ih σ' m' hs' ρ ρ' u v' hr cu e') eb'
      rw [r.2.2, ofVal_bool]
  | @angleAct _ _ a u ca cu =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "<<A>>_" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : c.lookup ρ "<<A>>_" = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [op_angleAct c hl] at ev
    obtain ⟨b, eb, rfl⟩ := bool_map_ok ev
    rw [den, l2]
    show Rep M ι _ (M.conj (M.den ρ' a m) (M.not (M.eq (M.prime (M.den ρ' u) m) (M.den ρ' u m))))
    subst hc
    refine rep_ofBool (connective_rep (o := "/\\") (.inl rfl) (fun b' eb' => ?_) (fun b' eb' => ?_) eb)
    · obtain ⟨va, ea, eb'⟩ := bind_ok eb'
      rw [(ih σ m hs ρ ρ' a va hr ca ea).2.2]; exact asBool_rep b' eb'
    · rcases eu : (tie Oracle.exec w n).unchanged σ ρ u with _ | b0
      · rw [eu] at eb'; cases eb'
      rw [eu] at eb'; cases eb'
      have r := unchanged_rep h hι hw hs hr cu (fun σ' m' hs' v' e' => ih σ' m' hs' ρ ρ' u v' hr cu e') eu
      rw [r.2.2, ofVal_bool]
      cases b0
      · show M.cond M.FALSE M.FALSE M.TRUE = _; rw [cond_neg not_holds_false]; rfl
      · show M.cond M.TRUE M.FALSE M.TRUE = _; rw [cond_pos rfl]; rfl
  | @boxSet _ _ a x ca hx =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "[A]_" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : c.lookup ρ "[A]_" = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [op_boxAct c hl] at ev
    obtain ⟨b, eb, rfl⟩ := bool_map_ok ev
    rw [den, l2]
    show Rep M ι _ (M.disj (M.den ρ' a m) (M.eq (M.prime (M.den ρ' (.name x)) m) (M.den ρ' (.name x) m)))
    subst hc
    refine rep_ofBool (connective_rep (o := "\\/") (.inr (.inl rfl)) (fun b' eb' => ?_) (fun b' eb' => ?_) eb)
    · obtain ⟨va, ea, eb'⟩ := bind_ok eb'
      rw [(ih σ m hs ρ ρ' a va hr ca ea).2.2]; exact asBool_rep b' eb'
    · rw [(unchanged_builtin h hι hw hv hs hr hx eb').2.2, ofVal_bool]
  | @angleSet _ _ a x ca hx =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "<<A>>_" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : c.lookup ρ "<<A>>_" = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [op_angleAct c hl] at ev
    obtain ⟨b, eb, rfl⟩ := bool_map_ok ev
    rw [den, l2]
    show Rep M ι _ (M.conj (M.den ρ' a m) (M.not (M.eq (M.prime (M.den ρ' (.name x)) m) (M.den ρ' (.name x) m))))
    subst hc
    refine rep_ofBool (connective_rep (o := "/\\") (.inl rfl) (fun b' eb' => ?_) (fun b' eb' => ?_) eb)
    · obtain ⟨va, ea, eb'⟩ := bind_ok eb'
      rw [(ih σ m hs ρ ρ' a va hr ca ea).2.2]; exact asBool_rep b' eb'
    · rcases eu : (tie Oracle.exec w n).unchanged σ ρ (.name x) with _ | b0
      · rw [eu] at eb'; cases eb'
      rw [eu] at eb'; cases eb'
      rw [(unchanged_builtin h hι hw hv hs hr hx eu).2.2, ofVal_bool]
      cases b0
      · show M.cond M.FALSE M.FALSE M.TRUE = _; rw [cond_neg not_holds_false]; rfl
      · show M.cond M.TRUE M.FALSE M.TRUE = _; rw [cond_pos rfl]; rfl
  | @memSet _ _ o a S ho' ca cs =>
    have ho : o ∈ coreOps := by rcases ho' with rfl | rfl <;> simp [coreOps]
    have ⟨l1, l2⟩ := hr.lookup_core ho
    generalize hc : tie Oracle.exec w n = c at ih ihS ev
    have hl : c.lookup ρ o = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp ho l2]
    simp only [List.map_cons, List.map_nil]
    rcases op_shape c (σ := σ) (args := [a, S]) hl ho with e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · rcases ho' with rfl | rfl <;> exact absurd h' (by decide)
    · rcases ho' with rfl | rfl <;> rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases ho' with rfl | rfl <;> rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_vals (by rcases ho' with rfl | rfl <;> decide) ev fun b hb vb eb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact force_ground c (ih σ m hs ρ ρ' b vb hr ca eb).1
      · exact (ihS σ m hs ρ ρ' b vb hr cs eb).force c
    obtain ⟨va, vS, ea, eS, rfl⟩ := mapM_two e2
    obtain ⟨ga, wa, ea'⟩ := ih σ m hs ρ ρ' a va hr ca ea
    have mS := (ihS σ m hs ρ ρ' S vS hr cs eS).memRep h hι
    subst hc
    rcases ho' with rfl | rfl
    · rw [strict_in] at e3
      obtain ⟨b, eb, rfl⟩ := bool_map_ok e3
      refine rep_of_holds (isBool_mem h) ?_
      show M.holds (M.mem _ _) ↔ _
      rw [ea']; exact (mS n (Nat.le_refl _) va b ga wa eb).symm
    · rw [strict_notin] at e3
      rcases eb : (tie Oracle.exec w n).mem va vS with _ | b
      · rw [eb] at e3; cases e3
      rw [eb] at e3; cases e3
      refine rep_of_holds isBool_not ?_
      show M.holds (M.not (M.mem _ _)) ↔ _
      rw [holds_not, ea', ← mS n (Nat.le_refl _) va b ga wa eb]; cases b <;> simp
  | @subSet _ _ a S ca cs =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "\\subseteq" ∈ coreOps by decide)
    generalize hc : tie Oracle.exec w n = c at ih ihS ev
    have hl : c.lookup ρ "\\subseteq" = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp (by decide) l2]
    simp only [List.map_cons, List.map_nil]
    rcases op_shape c (σ := σ) (args := [a, S]) hl (by decide) with e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_vals (by decide) ev fun b hb vb eb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact (ihS σ m hs ρ ρ' b vb hr ca eb).force c
      · exact (ihS σ m hs ρ ρ' b vb hr cs eb).force c
    obtain ⟨va, vS, ea, eS, rfl⟩ := mapM_two e2
    have ra := ihS σ m hs ρ ρ' a va hr ca ea
    have mS := (ihS σ m hs ρ ρ' S vS hr cs eS).memRep h hι
    subst hc
    exact subseteq_setRep h (Nat.le_refl _) hι ra mS e3
  | @eqSet _ _ o a b ho' ca cb =>
    have ho : o ∈ coreOps := by rcases ho' with rfl | rfl <;> simp [coreOps]
    have ⟨l1, l2⟩ := hr.lookup_core ho
    have hl : (tie Oracle.exec w n).lookup ρ o = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp ho l2]
    simp only [List.map_cons, List.map_nil]
    rw [op_eq _ hl ho'] at ev
    split at ev
    · rename_i hs
      cases Expr.eq_of_same a hs
      cases ev
      rcases ho' with rfl | rfl
      · show Rep M ι _ (M.eq _ _); rw [M.refl]; exact rep_ofBool (by simp)
      · show Rep M ι _ (M.not (M.eq _ _)); rw [M.refl, not, cond_pos rfl]; exact rep_ofBool (by simp)
    replace ev := predicate_ok ev
    rcases bothOpen_eq (operand o ((tie Oracle.exec w n).ev σ ρ a)) (operand o ((tie Oracle.exec w n).ev σ ρ b))
      (fun x y => do (tie Oracle.exec w n).strict o (← [x, y].mapM (tie Oracle.exec w n).force)) with e2 | ⟨why, e2⟩
    · rw [e2] at ev
      rcases ea : operand o ((tie Oracle.exec w n).ev σ ρ a) with _ | va
      · rw [ea] at ev; cases ev
      rcases eb : operand o ((tie Oracle.exec w n).ev σ ρ b) with _ | vb
      · rw [ea, eb] at ev; cases ev
      rw [ea, eb] at ev; simp only [bind, Except.bind] at ev
      have ra := ihS σ m hs ρ ρ' a va hr ca (operand_ok_iff.1 ea)
      have rb := ihS σ m hs ρ ρ' b vb hr cb (operand_ok_iff.1 eb)
      rw [mapM_forced _ (by simp; exact ⟨ra.force _, rb.force _⟩)] at ev
      dsimp only at ev
      rcases ho' with rfl | rfl
      · rw [strict_eq] at ev
        obtain ⟨r, er, rfl⟩ := bool_map_ok ev
        exact eq_setRep h hι ra rb er
      · rw [strict_ne] at ev
        rcases er : (tie Oracle.exec w n).eq va vb with _ | r
        · rw [er] at ev; cases ev
        rw [er] at ev; cases ev
        have re := eq_setRep h hι ra rb er
        refine rep_of_holds isBool_not ?_
        show M.holds (M.not (M.eq _ _)) ↔ _
        rw [holds_not, holds_of_rep re]; cases r <;> simp
    · rw [e2] at ev; cases ev
  | @recfcn _ _ x f s b hx hxR hf cs cb =>
    simp only [Ctx.eval] at ev
    obtain ⟨S, eS, ev⟩ := bind_ok ev
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have rS := ih σ m hs ρ ρ' s S₀ hr cs es
    have cS := ev_canon es
    rw [force_ground _ rS.1] at ef; cases ef
    obtain ⟨gS, wS, eS'⟩ := rS
    rw [den]; simp only
    rw [eS']
    cases gS with
    | @set l gl =>
      unfold Ctx.binder at ev
      simp only at ev
      split at ev
      · obtain ⟨L, eL, ev⟩ := bind_ok ev
        unfold Ctx.whole at eL
        split at eL
        · simp [unknown, throw, throwThe, MonadExceptOf.throw] at eL
        cases eL
        cases cS with
        | set hcl _ =>
          exact recfcn_rep h hι ihLow hs hr (by omega) hx hxR hf cb (fun u hu => ⟨gl u hu, wf_set.1 wS u hu⟩) hcl ev
      · rename_i hp
        cases cS with
        | set hcl _ =>
          exact recfcn_rep h hι ihLow (hs.cur (by simpa using hp)) hr (by omega) hx hxR hf cb (fun u hu => ⟨gl u hu, wf_set.1 wS u hu⟩) hcl ev
    | _ => simp [Ctx.binder, unknown, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ev
  | @recfcnSet _ _ x f s b hx hxR hf cs hbp cb =>
    simp only [Ctx.eval] at ev
    obtain ⟨S, eS, ev⟩ := bind_ok ev
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have rS := ihS σ m hs ρ ρ' s S₀ hr cs es
    have cS := ev_canon es
    rw [rS.force] at ef; cases ef
    rcases rS with ⟨gS, wS, eS'⟩ | ⟨⟨L, rfl⟩, -, -⟩
    · rw [den]; simp only
      rw [eS']
      cases gS with
      | @set l gl =>
        unfold Ctx.binder at ev
        simp only at ev
        split at ev
        · obtain ⟨L, eL, ev⟩ := bind_ok ev
          unfold Ctx.whole at eL
          split at eL
          · simp [unknown, throw, throwThe, MonadExceptOf.throw] at eL
          cases eL
          cases cS with
          | set hcl _ =>
            exact recfcn_rep h hι ihLow hs hr (by omega) hx hxR hf cb (fun u hu => ⟨gl u hu, wf_set.1 wS u hu⟩) hcl ev
        · rename_i hp
          cases cS with
          | set hcl _ =>
            exact recfcn_rep h hι ihLow (hs.cur (by simpa using hp)) hr (by omega) hx hxR hf cb (fun u hu => ⟨gl u hu, wf_set.1 wS u hu⟩) hcl ev
      | _ => simp [Ctx.binder, unknown, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ev
    · unfold Ctx.binder at ev
      simp only at ev
      cases L <;> simp [hbp, unknown, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ev
  | @appSelf _ _ f a hfO hfR ca =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
    rcases op_shape (tie Oracle.exec w n) (σ := σ) (args := [.name f, a]) hl (by decide) with
      e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_app ev
    obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
    have e4 : (tie Oracle.exec w n).app vf va = .ok v := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
    have ra := ih σ m hs ρ ρ' a va hr ca ea
    simp only [List.map_cons, List.map_nil]
    rcases hr.lookup (hr.ops f hfO) with ⟨-, -, hn⟩ | ⟨_, _, -, -, -, hR⟩ | ⟨_, _, _, _, _, -, -, -, -, hR⟩ |
      ⟨ps, d, ρ₀, _, h1, -, ⟨_, _, _, _, _, hps, -⟩, -⟩ | ⟨_, _, _, _, _, -, -, -, -, -, hR⟩ | ⟨L, F, ρ₀, h1, hL, hLc, h2, hF, -, -⟩ |
      ⟨O₀, R₀, y₀, a₀, b₀, ρ₀, ρ₀', h1, h2, hn, r0, -, -⟩ | ⟨_, _, -, hJ, -⟩
    rotate_left 6
    · have hvf : vf = .lazy (.fcn (.lazy .nat) y₀ (.letIn f [] (.name "$self") (natIf y₀ a₀ b₀)) ρ₀ σ) := by
        match n, ef with
        | 0, ef => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
        | j + 1, ef =>
          change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.name f) = .ok vf at ef
          rcases e5 : (tie Oracle.exec w j).eval σ ρ (.name f) with _ | v₁
          · rw [e5] at ef; cases ef
          rw [e5] at ef; cases ef
          simp only [Ctx.eval] at e5
          rw [lookup_eq, hw, h1] at e5
          match j, e5 with
          | 0, e5 => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e5
          | i + 1, e5 =>
            change Val.canon <$> (tie Oracle.exec w i).eval σ ρ₀ (natRec f y₀ a₀ b₀) = .ok v₁ at e5
            rcases e6 : (tie Oracle.exec w i).eval σ ρ₀ (natRec f y₀ a₀ b₀) with _ | v₂
            · rw [e6] at e5; cases e5
            rw [e6] at e5; cases e5
            rw [natRec_eval hw hv r0 e6]
            unfold Val.canon; unfold Val.canon; rfl
      subst hvf
      show Rep M ι v (M.fapply _ _)
      rw [den, h2]
      exact natRec_rep h hι ihLow hs r0 (Nat.le_of_lt hN) hn.hx hn.hxR hn.hf hn.core rfl hn.hxf hn.pa hn.pb
        (Nat.le_refl _) (ev_canon ea) ra e4
    · obtain ⟨ps, hps, h1⟩ := hJ hfO
      cases ps with
      | nil => exact absurd rfl hps
      | cons =>
        exfalso
        cases n with
        | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
        | succ n' =>
          change Val.canon <$> (tie Oracle.exec w n').eval σ ρ (.name f) = .ok vf at ef
          simp [Ctx.eval, lookup_eq, hw, h1, undef, throw, throwThe, MonadExceptOf.throw, Functor.map,
            Except.map] at ef
    · exact absurd hfO hn
    · exact absurd hfR hR
    · exact absurd hfR hR
    · exfalso
      match n, ef with
      | 0, ef => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
      | j + 1, ef =>
        change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.name f) = .ok vf at ef
        rcases e5 : (tie Oracle.exec w j).eval σ ρ (.name f) with _ | v₁
        · rw [e5] at ef; cases ef
        cases ps with
        | nil => exact hps rfl
        | cons => simp [Ctx.eval, lookup_eq, hw, h1, undef, throw, throwThe, MonadExceptOf.throw] at e5
    · exact absurd hfR hR
    · have hvf : vf = L := by
        match n, ef with
        | 0, ef => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
        | j + 1, ef =>
          change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.name f) = .ok vf at ef
          rcases e5 : (tie Oracle.exec w j).eval σ ρ (.name f) with _ | v₁
          · rw [e5] at ef; cases ef
          rw [e5] at ef; cases ef
          simp only [Ctx.eval] at e5
          rw [lookup_eq, hw, h1] at e5
          match j, e5 with
          | 0, e5 => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e5
          | i + 1, e5 =>
            change Val.canon <$> (tie Oracle.exec w i).eval σ ρ₀ (.name "$self") = .ok v₁ at e5
            rcases e6 : (tie Oracle.exec w i).eval σ ρ₀ (.name "$self") with _ | v₂
            · rw [e6] at e5; cases e5
            rw [e6] at e5; cases e5
            simp only [Ctx.eval] at e6
            rw [lookup_eq, hL] at e6
            cases e6
            rw [hLc, hLc]
      subst hvf
      show Rep M ι v (M.fapply _ _)
      rw [den, h2]
      exact hF n hN va _ v (ev_canon ea) ra e4
  | @appMap _ _ x s body a hx hxR cs cb hself ca =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
    rcases op_shape (tie Oracle.exec w n) (σ := σ) (args := [.bind .fcn x s body, a]) hl (by decide) with
      e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_app ev
    obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
    have e4 : (tie Oracle.exec w n).app vf va = .ok v := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
    have ra := ih σ m hs ρ ρ' a va hr ca ea
    simp only [List.map_cons, List.map_nil]
    show Rep M ι v (M.fapply _ _)
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := by
      cases n with
      | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
      | succ j => exact ⟨j, rfl⟩
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) = .ok vf at ef
    rcases e5 : (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) with _ | v₀
    · rw [e5] at ef; cases ef
    rw [e5] at ef; cases ef
    simp only [Ctx.eval] at e5
    obtain ⟨S, eS, e5⟩ := bind_ok e5
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have ihj : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
        (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m) :=
      fun σ m hs ρ ρ' e v hr ce ev => ihLow j (by omega) N (by omega) σ m hs ρ ρ' e v hr ce ev
    have sbj : SoundBelow M ι θ Δ w j := fun i hi N' hN' {O R} σ m hs ρ ρ' e v hr ce ev =>
      ihLow i (by omega) N' hN' σ m hs ρ ρ' e v hr ce ev
    have rS := ihSLow j (by omega) j (Nat.le_refl _) (by omega) sbj σ m hs ρ ρ' s S₀ hr cs es
    rw [rS.force] at ef; cases ef
    rcases rS with rS | ⟨⟨L, rfl⟩, hL, mS, -⟩
    · have rf := rep_canon h (binder_rep h hι (b := .fcn) ihj hs hr nofun nofun hx hxR cs.not_any cb rS e5)
      rw [rf.2.2, ra.2.2]
      exact app_rep h hι ⟨rf.1, rf.2.1, rfl⟩ ⟨ra.1, ra.2.1, rfl⟩ e4
    · cases binder_fcn_lazy e5
      exact map_app_rep h hs hr ihj hx hxR cb hself mS ra (by unfold Val.canon at e4; exact e4)
  | @pre _ _ o args ho hargs =>
    obtain ⟨l1, -⟩ := hr.lookup_prelude (pre_reserved _ ho) (pre_ne_self ho)
    generalize hc : tie Oracle.exec w n = c at ih ev
    have hl : c.lookup ρ o = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    have hop : c.op σ ρ o args = Ctx.op.strictOp c σ ρ o args := by
      have ho' := ho
      simp only [preOps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ho'
      rcases ho' with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
      all_goals rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨f, rest⟩⟩⟩⟩ <;> simp at h1
      all_goals unfold Ctx.op; rw [hl]; rfl
    rw [hop] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_ok ev
    have ⟨hg, hm⟩ := mapM_rep (g := fun a => M.den ρ' a m)
      (fun a ha v ea => ih σ m hs ρ ρ' a v hr (hargs a ha) (operand_ok_iff.1 ea)) e2
    have e4 : c.strict o vs = .ok v := by
      rcases e3 with ⟨rfl, -⟩ | ⟨vs', e3, e4⟩
      · simp [preOps] at ho
      · rw [mapM_force c fun v hv => (hg v hv).1] at e3; cases e3; exact e4
    have hlen : vs.length = args.length := by simpa using (congrArg List.length hm).symm
    rw [den_pre hr ho (denArgs_exp hr hargs), hm]
    exact pre_rep h hι (hlen ▸ ho) hg (hc ▸ e4)
  | @preSet _ _ o a ho cs =>
    have ho1 : (o, [a].length) ∈ preOps := by rw [List.length_singleton]; rcases ho with rfl | rfl | rfl <;> decide
    obtain ⟨l1, -⟩ := hr.lookup_prelude (pre_reserved _ ho1) (pre_ne_self ho1)
    generalize hc : tie Oracle.exec w n = c at ih ihS ev
    have hl : c.lookup ρ o = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    have hop : c.op σ ρ o [a] = Ctx.op.strictOp c σ ρ o [a] := by
      rcases ho with rfl | rfl | rfl <;> (unfold Ctx.op; rw [hl]; rfl)
    rw [hop] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_vals (by rcases ho with rfl | rfl | rfl <;> decide) ev fun b hb vb eb => by
      simp only [List.mem_singleton] at hb; subst hb; exact (ihS σ m hs ρ ρ' b vb hr cs eb).force c
    obtain ⟨va, ea, rfl⟩ := mapM_one e2
    have hd := cs.denArgs hr fun g hg ps d ρ₀ h1 => by
      subst hg
      cases ps with
      | nil => rfl
      | cons =>
        subst hc
        cases n with
        | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
        | succ n' =>
          change Val.canon <$> (tie Oracle.exec w n').eval σ ρ (.name g) = .ok va at ea
          simp [Ctx.eval, lookup_eq, hw, h1, undef, throw, throwThe, MonadExceptOf.throw, Functor.map,
            Except.map] at ea
    rw [den_pre hr ho1 hd]
    simp only [List.map_cons, List.map_nil]
    have ra := ihS σ m hs ρ ρ' a va hr cs ea
    subst hc
    exact preSet_rep h hι ho ra e3

omit hι hw hv in
/-- `{x \in S : P}` kept unevaluated, of an `S` that stands for `A` as `\in`
asks of it at depths to `K`, and a `P` of the fragment: as `\in` asks of
it at depths to `K + 1`, where the expressions ref evaluates below it
stand for their values. -/
theorem memRep_filter {K N O R} {S : Val} {A : U} {x : _root_.String} {p : Expr} {σ : St} {m : Moment U}
    (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hx : x ∉ reserved)
    (hxR : x ∉ R) (cp : Core θ O R p) (rS : MemRep M ι w K S A) (sb : SoundBelow M ι θ Δ w (K + 1)) (hKN : K ≤ N) :
    MemRep M ι w (K + 1) (.lazy (.filter S x p ρ σ))
      (M.subsetOf A fun u => M.den ((x, .exp fun _ => u) :: ρ') p m) := fun n hn a r ga wa e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    obtain ⟨t, et, e⟩ := bind_ok e
    have ht := rS k (by omega) a t ga wa et
    rw [holds_mem_subsetOf h]
    cases t
    · simp only [Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at e
      subst e
      simp only [Bool.false_eq_true, false_iff, not_and]
      exact fun hm => absurd (ht.2 hm) (by simp)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e
      obtain ⟨v, ev, eb⟩ := bind_ok e
      cases asBool_ok eb
      have rv := sb k (by omega) N (by omega) σ m hs _ _ p _ (.val hx hxR ⟨ga, wa, rfl⟩ hr) cp ev
      rw [← holds_of_rep rv]
      simp only [true_iff] at ht ⊢
      exact ⟨fun hp => ⟨ht, hp⟩, And.right⟩

omit hι hw hv in
/-- A value in canonical form stands for the set the value does. -/
theorem SetRep.canon {K : _root_.Nat} {v : Val} {Y : U} (r : SetRep M ι w K v Y) : SetRep M ι w K v.canon Y := by
  rcases r with r | ⟨⟨L, rfl⟩, hL, r, hi⟩
  · exact .inl (rep_canon h r)
  · exact .inr ⟨⟨L, by unfold Val.canon; rfl⟩, by unfold Val.canon; exact hL, by unfold Val.canon; exact r,
      by unfold Val.canon; exact hi⟩

omit hι hw hv in
/-- A set of values standing for sets, in canonical form: `canon` keeps one
of the values of each code, and each value kept unevaluated. -/
theorem setsRep_canon {K : _root_.Nat} {out : List Val} {X : U} (rs : SetsRep M ι w K out X) :
    ∃ out', (Val.set out).canon = .set out' ∧ SetsRep M ι w K out' X := by
  rw [canon_set]
  refine ⟨_, rfl, fun u hu => ?_, fun Y hY => ?_⟩
  · obtain ⟨⟨v, hv⟩, -, rfl⟩ := List.mem_map.1 (mem_sortBy Val.code hu)
    obtain ⟨Y, hY, rv⟩ := rs.1 v hv
    exact ⟨Y, hY, rv.canon h⟩
  · obtain ⟨v, hv, rv⟩ := rs.2 Y hY
    have hc : v.canon ∈ out.attach.map fun ⟨a, _⟩ => a.canon := List.mem_map.2 ⟨⟨v, hv⟩, List.mem_attach _ _, rfl⟩
    by_cases hg : v.canon.ground
    · obtain ⟨b, hb, e⟩ := sortBy_complete Val.code hc
      have gb : b.ground := by
        cases hb' : b.ground
        · have := code_lt_six hg
          rw [← e] at this
          simp [Val.code, hb'] at this
        · rfl
      exact ⟨b, hb, by rw [code_inj gb hg e]; exact rv.canon h⟩
    · exact ⟨_, mem_sortBy_six Val.code hc (by simp [Val.code, hg]), rv.canon h⟩

omit h hι hw hv in
theorem foldFcn_eq (c : Ctx) : ∀ (g out out' : List (Val × Val)), g.foldlM (fcnStep c) out = .ok out' →
    out' = out ++ g
  | [], out, out', e => by cases e; simp
  | (k, v) :: g, out, out', e => by
    rw [List.foldlM_cons] at e
    obtain ⟨out₁, e1, e⟩ := bind_ok e
    unfold fcnStep at e1
    obtain ⟨b, -, e1⟩ := bind_ok e1
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at e1
      cases e1
      simpa using foldFcn_eq c g _ _ e
    · simp [undef, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at e1

omit h hι hw hv in
/-- A function ref makes is of the pairs it is given. -/
theorem mkFcn_fcn {c : Ctx} {g : List (Val × Val)} {r : Val} (e : c.mkFcn g = .ok r) : r = .fcn g := by
  rw [mkFcn_eq] at e
  obtain ⟨g', eg', e⟩ := bind_ok (show (do let g' ← g.foldlM (fcnStep c) []; pure (Val.fcn g')) = .ok r from e)
  cases e
  simpa using foldFcn_eq c g [] g' eg'

omit hw hv in
/-- A function ref makes from a graph of keys it knows has keys no two equal in any model. -/
theorem mkFcn_nodup {n : _root_.Nat} {c : Ctx} (hc : c = tie Oracle.exec w n) {g : List (Val × Val)} {r : Val}
    (hk : ∀ p ∈ g, Ground p.1 ∧ M.Wf ι p.1) (e : c.mkFcn g = .ok r) : (g.map fun p => M.ofVal ι p.1).Nodup := by
  rw [mkFcn_eq] at e
  obtain ⟨g', eg', -⟩ := bind_ok (show (do let g' ← g.foldlM (fcnStep c) []; pure (Val.fcn g')) = .ok r from e)
  obtain ⟨e', nd⟩ := fcn_fold h hι hc g [] g' (fun p hp => hk p (by simpa using hp)) (by simp) eg'
  simp only [List.nil_append] at e'; subst e'; exact nd

omit hι hw hv in
/-- A record's function, at the name of a field, gives the field's set. -/
theorem record_fapply {ρ' : Scope U} {m : Moment U} {fs : List (_root_.String × Expr)}
    (nd : (fs.map fun fe => M.str fe.1).Nodup) {i : _root_.Nat} (hi : i < fs.length) :
    M.fapply (M.Fcn (M.enum (fs.map fun fe => M.str fe.1)) fun y =>
      M.Case (M.tuple ((fs.map fun fe => M.str fe.1).map (M.eq y))) (M.tuple ((M.denFields ρ' fs).map (· m))))
      (M.str fs[i].1) = M.den ρ' fs[i].2 m := by
  rw [Fcn_apply h ((holds_mem_enum h).2 (List.mem_map.2 ⟨fs[i], List.getElem_mem hi, rfl⟩))]
  refine Case_eq h (by simp [denFields_eq]) ⟨i, by simp [hi], by simp only [List.getElem_map]; exact holds_eq.2 rfl⟩
    (fun j hj hp => ?_)
  simp only [List.getElem_map] at hp hj
  have := nd.eq_of_getElem_eq (i := i) (j := j) (by simp [hi]) (by simpa using hj)
    (by simp only [List.getElem_map]; exact holds_eq.1 hp)
  subst this
  simp only [denFields_eq, List.getElem_map]

omit hw hv in
/-- A function ref makes, in canonical form, of keys it knows, its values standing for what `F`
gives at its keys as sets: applied where ref gives a value, it gives `F`'s value there, kept
unevaluated or not. -/
theorem app_keyed_setRep {k K : _root_.Nat} {g : List (Val × Val)} {F A : U} {va r : Val}
    (hk : ∀ p ∈ g, Ground p.1 ∧ M.Wf ι p.1)
    (hv : ∀ p ∈ g, SetRep M ι w K p.2 (M.fapply F (M.ofVal ι p.1))) (ra : Rep M ι va A)
    (e : (tie Oracle.exec w k).app (Val.fcn g).canon va = .ok r) : SetRep M ι w K r (M.fapply F A) := by
  have hg : ∃ g', (Val.fcn g).canon = .fcn g' ∧ (∀ p ∈ g', Ground p.1 ∧ M.Wf ι p.1) ∧
      ∀ p ∈ g', SetRep M ι w K p.2 (M.fapply F (M.ofVal ι p.1)) := by
    refine ⟨_, by unfold Val.canon; rfl, fun p hp => ?_, fun p hp => ?_⟩ <;>
    · obtain ⟨⟨q, hq⟩, -, rfl⟩ := List.mem_map.1 (mem_sortBy _ hp)
      have rk := rep_canon h (u := M.ofVal ι q.1) ⟨(hk q hq).1, (hk q hq).2, rfl⟩
      first | exact ⟨rk.1, rk.2.1⟩ | (simp only [← rk.2.2]; exact (hv q hq).canon h)
  obtain ⟨g', hg', hk', hv'⟩ := hg
  rw [hg'] at e
  cases k with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
  | succ j =>
    change (tie Oracle.exec w j).apply (.fcn g') va = .ok r at e
    unfold Ctx.apply at e
    obtain ⟨p, hp, ea, rfl⟩ := lookupIn_rep h hι (n := j) rfl ra.1 ra.2.1 g' hk' e
    rw [ra.2.2, ea]; exact hv' p hp

omit hw hv in
/-- `{b : y \in s}` of set expressions: its values stand for the sets of
its members. -/
theorem map_setsRep {n K N : _root_.Nat} {O R} {σ : St} {m : Moment U} {ρ : Env} {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (ihS : ∀ {O R} ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    {y : _root_.String} {s b : Expr} (hy : y ∉ reserved) (hyR : y ∉ R) (cs : SetE θ O R s) (cb : SetE θ O R b)
    {va : Val} (ev : (tie Oracle.exec w n).eval σ ρ (.bind .map y s b) = .ok va) :
    ∃ out, va = .set out ∧ SetsRep M ι w K out (M.den ρ' (.bind .map y s b) m) := by
  simp only [Ctx.eval] at ev
  obtain ⟨S, eS, ev⟩ := bind_ok ev
  obtain ⟨S₀, es, ef⟩ := bind_ok eS
  have rS := ihS ρ ρ' s S₀ hr cs es
  rw [rS.force] at ef; cases ef
  unfold Ctx.binder at ev; simp only at ev
  obtain ⟨l, el, ev'⟩ := bind_ok ev
  rcases rS with ⟨gS, wS, eS'⟩ | ⟨⟨L, rfl⟩, -⟩
  · cases gS with
    | @set l' gl =>
      simp only [asSet, pure, Except.pure, Except.ok.injEq] at el; subst l'
      obtain ⟨vs, evs, ev''⟩ := bind_ok ev'
      obtain ⟨hl, hv⟩ := mapM_getElem evs
      have hB : ∀ i (hi : i < l.length), SetRep M ι w K (vs[i]'(hl ▸ hi))
          (M.den ((y, .exp fun _ => M.ofVal ι l[i]) :: ρ') b m) := fun i hi =>
        ihS _ _ b _ (.val hy hyR ⟨gl _ (List.getElem_mem _), wf_set.1 wS _ (List.getElem_mem _), rfl⟩ hr) cb
          (soft_ok (hv i hi))
      have hden : M.den ρ' (.bind .map y s b) m =
          M.setOfAll (M.den ρ' s m) fun u => M.den ((y, .exp fun _ => u) :: ρ') b m := by
        simp only [den]
      rw [hden]
      refine mkSet_setsRep h hι (fun v hvs => ?_) (fun Y hY => ?_) ev''
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvs
        refine ⟨_, ?_, hB i (by omega)⟩
        rw [holds_mem_setOfAll h, eS', ofVal_set]
        exact ⟨_, (holds_mem_enum h).2 (List.mem_map_of_mem (List.getElem_mem _)), rfl⟩
      · rw [holds_mem_setOfAll h, eS', ofVal_set] at hY
        obtain ⟨u, hu, rfl⟩ := hY
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((holds_mem_enum h).1 hu)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact ⟨_, List.getElem_mem _, hB i hi⟩
    | _ => simp [asSet, unknown, throw, throwThe, MonadExceptOf.throw] at el
  · simp [asSet, unknown, throw, throwThe, MonadExceptOf.throw] at el

/-- What ref finds of a `FinSet` expression, pinning the set: a value
with nothing kept unevaluated, or `SUBSET` of one. -/
def Pinned (M : Model U) (ι : _root_.String → U) (v : Val) (S : U) : Prop :=
  Rep M ι v S ∨ ∃ s, v = .lazy (.subset s) ∧ Ground s ∧ M.Wf ι s ∧ S = M.SUBSET (M.ofVal ι s)

omit h hι hw hv in
/-- A value pins one set. -/
theorem Pinned.eq {v : Val} {S S' : U} (p : Pinned M ι v S) (p' : Pinned M ι v S') : S = S' := by
  rcases p with ⟨g, -, rfl⟩ | ⟨s, rfl, -, -, rfl⟩
  · rcases p' with ⟨-, -, rfl⟩ | ⟨s', rfl, -, -, -⟩
    · rfl
    · cases g
  · rcases p' with ⟨g, -, -⟩ | ⟨s', e, -, -, rfl⟩
    · cases g
    · cases e; rfl

omit hw hv in
theorem Pinned.setRep {K : _root_.Nat} {v : Val} {S : U} (p : Pinned M ι v S) : SetRep M ι w K v S := by
  rcases p with r | ⟨s, rfl, gs, ws, rfl⟩
  · exact .inl r
  · exact setRep_lazy (by rfl) (fun j hj => memRep_subset h (memRep_of_rep h hι (K := K) ⟨gs, ws, rfl⟩) j (by omega))
      fun e => by simp [Lazy.infinite] at e

omit hι hw hv in
theorem Pinned.canon {v : Val} {S : U} (p : Pinned M ι v S) : Pinned M ι v.canon S := by
  rcases p with r | ⟨s, rfl, gs, ws, rfl⟩
  · exact .inl (rep_canon h r)
  · exact .inr ⟨s, by unfold Val.canon; rfl, gs, ws, rfl⟩

omit hι hv in
/-- A recursive operator's call ref evaluates, of a `FinSet` body, stands
for the set ref's value pins: of each operator with the values `n`
expansions fix, the body means that set, so `n + 1` expansions fix it. -/
theorem staged_pinned {n N : _root_.Nat}
    (ihP : ∀ N', n ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N' O R ρ ρ' → FinSet θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Pinned M ι v (M.den ρ' e m))
    (hN : n < N) {σ : St} {m : Moment U} (hs : StRep M ι σ m) {env : Env} {O₁ R₁ : List _root_.String} {d : Expr}
    (cd : FinSet θ O₁ R₁ d) {v : Val} (ev : (tie Oracle.exec w n).ev σ env d = .ok v)
    {i : _root_.Nat} {T : (_root_.Nat × List (Arg U) × Moment U → U) → _root_.Nat × List (Arg U) × Moment U → U} {H : _root_.Nat × List (Arg U) × Moment U → U}
    {as : List (Arg U)} {call : Exp U} (hcall : ∀ m, call m = H (i, as, m))
    (hf : ∀ b v, fixedAt T N b = some v → H b = v)
    (hvs : ∀ j, j < N → ∀ H' : _root_.Nat × List (Arg U) × Moment U → U, (∀ b v, fixedAt T j b = some v → H' b = v) →
      ∃ σ'', EnvRep M ι θ Δ w j O₁ R₁ env σ'' ∧ ∀ m, M.den σ'' d m = T H' (i, as, m)) :
    Pinned M ι v (call m) := by
  have each : ∀ G' : _root_.Nat × List (Arg U) × Moment U → U, (∀ a v, fixedAt T n a = some v → G' a = v) →
      Pinned M ι v (T G' (i, as, m)) := fun G' hG' => by
    obtain ⟨σ'', r'', e''⟩ := hvs n hN G' hG'
    rw [← e'' m]; exact ihP n (Nat.le_refl _) σ m hs _ _ d v r'' cd ev
  have p₀ := each (fun a => (fixedAt T n a).getD M.default) fun a w hw => by simp [hw]
  have hfix : fixedAt T (n + 1) (i, as, m) = some (T (fun a => (fixedAt T n a).getD M.default) (i, as, m)) :=
    fixedAt_of fun G' hG' => (each G' hG').eq p₀
  rw [hcall m, hf _ _ (fixedAt_le hN hfix)]
  exact p₀

/-- Of a `FinSet` expression, ref's value pins the set the expression
means: by induction on depth, a recursive operator's call as
`staged_pinned` has it. -/
theorem finSet_pinned : ∀ (n : _root_.Nat), SoundBelow M ι θ Δ w (n + 1) → ∀ {N O R} {σ : St} {m : Moment U},
    StRep M ι σ m → ∀ {ρ : Env} {ρ' : Scope U} {e : Expr} {v : Val}, EnvRep M ι θ Δ w N O R ρ ρ' → n ≤ N →
    FinSet θ O R e → (tie Oracle.exec w n).ev σ ρ e = .ok v → Pinned M ι v (M.den ρ' e m)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ev => by
    simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
  | n + 1, sb, N, O, R, σ, m, hs, ρ, ρ', e, v, hr, hN, cf, ev => by
    have ihP : ∀ N', n ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N' O R ρ ρ' →
        FinSet θ O R e → (tie Oracle.exec w n).ev σ ρ e = .ok v → Pinned M ι v (M.den ρ' e m) :=
      fun N' hN' {O R} σ m hs ρ ρ' e v hr cf ev => finSet_pinned n (sb.mono (by omega)) hs hr hN' cf ev
    have core : ∀ {O R} {ρ : Env} {ρ' : Scope U} {e : Expr} {v : Val}, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
        (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m) :=
      fun hr ce ev => sb n (by omega) N (by omega) σ m hs _ _ _ _ hr ce ev
    have ev' := ev
    change Val.canon <$> (tie Oracle.exec w n).eval σ ρ e = .ok v at ev'
    rcases e1 : (tie Oracle.exec w n).eval σ ρ e with _ | v₀
    · rw [e1] at ev'; cases ev'
    rw [e1] at ev'; cases ev'
    cases cf with
    | core ce => exact .inl (sb (n + 1) (by omega) N hN σ m hs ρ ρ' e _ hr ce ev)
    | @subset a ca =>
      refine Pinned.canon h ?_
      obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (by decide) e1 fun b hb vb eb => by
        simp only [List.mem_singleton] at hb; subst hb; exact force_ground _ (core hr ca eb).1
      obtain ⟨va, ea, rfl⟩ := mapM_one e2
      rw [den_setOp (by decide) l2]
      obtain ⟨ga, wa, hA⟩ := core hr ca ea
      show Pinned M ι v₀ (M.SUBSET (M.den ρ' a m))
      rw [hA]
      rw [strict_SUBSET] at e3
      cases ga with
      | @set l gl =>
        simp only at e3
        split at e3
        · cases e3; exact .inr ⟨_, rfl, .set gl, wa, rfl⟩
        · cases e3; exact .inl (subsets_rep h fun u hu => ⟨gl u hu, wf_set.1 wa u hu⟩)
      | _ => simp [Val.isSet, unknown, throw, throwThe, MonadExceptOf.throw] at e3
    | @ite p a b cp ca cb =>
      refine Pinned.canon h ?_
      have ⟨l1, l2⟩ := hr.lookup_core (show "IF" ∈ coreOps by decide)
      have hl : (tie Oracle.exec w n).lookup ρ "IF" = none := by rw [lookup_eq, hw, l1]
      simp only [Ctx.eval] at e1
      rw [op_if (tie Oracle.exec w n) hl] at e1
      rw [den_coreOp (show "IF" ∈ coreOps by decide) l2]
      rcases eg : guard ((tie Oracle.exec w n).ev σ ρ p) with _ | bp
      · rw [eg] at e1; cases e1
      rw [eg] at e1; simp only [bind, Except.bind] at e1
      unfold guard at eg; replace eg := soft_ok eg
      rcases ep : (tie Oracle.exec w n).ev σ ρ p with _ | vp
      · rw [ep] at eg; cases eg
      rw [ep] at eg; simp only [bind, Except.bind] at eg
      cases asBool_ok eg
      have rp := core hr cp ep
      show Pinned M ι v₀ (M.cond (M.den ρ' p m) (M.den ρ' a m) (M.den ρ' b m))
      rw [rp.2.2, ofVal_bool]
      cases bp
      · simp only [Bool.false_eq_true, ↓reduceIte] at e1 ⊢
        rw [cond_neg not_holds_false]; exact ihP N (by omega) σ m hs ρ ρ' b v₀ hr cb e1
      · simp only [↓reduceIte] at e1 ⊢
        rw [cond_pos rfl]; exact ihP N (by omega) σ m hs ρ ρ' a v₀ hr ca e1
    | @call o args ho hargs hlam hka hoR hso hrc =>
      refine Pinned.canon h ?_
      generalize hc : tie Oracle.exec w n = c at e1
      simp only [Ctx.eval] at e1
      rcases hr.lookup (hr.ops o ho) with ⟨-, -, hn⟩ | ⟨v', u, h1, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, -⟩ |
        ⟨ps, d, ρ₀, G, h1, h2, hb, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, -⟩ | ⟨_, _, ρ₀, h1, -⟩ |
        ⟨_, _, y₀, a₀, b₀, ρ₀, _, h1, -⟩ | ⟨_, _, -, -, hJ⟩
      rotate_left 4
      · have hl : c.lookup ρ o = some (.expr d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
        unfold Ctx.op at e1; rw [hl] at e1
        simp [undef, throw, throwThe, MonadExceptOf.throw] at e1
      · have hl : c.lookup ρ o = some (.expr (.name "$self") ρ₀) := by rw [← hc, lookup_eq, hw, h1]
        unfold Ctx.op at e1; rw [hl] at e1
        simp [undef, throw, throwThe, MonadExceptOf.throw] at e1
      · have hl : c.lookup ρ o = some (.expr (natRec o y₀ a₀ b₀) ρ₀) := by rw [← hc, lookup_eq, hw, h1]
        unfold Ctx.op at e1; rw [hl] at e1
        simp [undef, throw, throwThe, MonadExceptOf.throw] at e1
      · exact absurd hJ hoR
      · exact absurd ho hn
      · have hl : c.lookup ρ o = some (.val v') := by rw [← hc, lookup_eq, hw, h1]
        unfold Ctx.op at e1; rw [hl] at e1
        simp [undef, throw, throwThe, MonadExceptOf.throw] at e1
      · have hl : c.lookup ρ o = some (.expr d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
        unfold Ctx.op at e1; rw [hl] at e1
        simp [undef, throw, throwThe, MonadExceptOf.throw] at e1
      · have hl : c.lookup ρ o = some (.op ps d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
        unfold Ctx.op at e1; rw [hl] at e1
        simp only at e1
        split at e1
        · simp [undef, throw, throwThe, MonadExceptOf.throw] at e1
        rename_i hlen
        obtain ⟨_, _, _, cd, r1, e⟩ := hr.callBound (O' := Oracle.exec) (n := n) hw hargs hlam hka h2 hb
          (by simpa using hlen)
        subst hc
        rcases e with e | ⟨-, -, i, T, H, hG, hf, hv⟩
        · rw [e]; exact ihP N (by omega) σ m hs _ _ d v₀ r1 (cd.fin hso hrc) e1
        · exact staged_pinned h hw ihP (by omega) hs (cd.fin hso hrc) e1 hG hf hv

omit hw hv in
/-- `UNION` of a value standing for a set of sets, as a definition, `SUBSET S`
or `a \cup b` gives one: ref answers only where it is enumerated, and then
every model agrees. -/
theorem union_setE_rep {k : _root_.Nat} {va r : Val} {A : U}
    (ra : SetRep M ι w K va A) (e : (tie Oracle.exec w k).strict1 "UNION" va = .ok r) :
    SetRep M ι w (K + 1) r (M.UNION A) := by
  rcases ra with ⟨ga, wa, rfl⟩ | ⟨⟨L, rfl⟩, -⟩
  · exact .inl (union_rep h hι rfl ⟨ga, wa, rfl⟩ e)
  · simp [strict1_union, asSet, bind, Except.bind, unknown, throw, throwThe, MonadExceptOf.throw] at e

/-- A set expression's value, enumerated or not, stands for the set. -/
theorem eval_set_rep {n N : _root_.Nat}
    (ihAny : ∀ N', n ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (ih : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (ihS : ∀ K, n ≤ K → K ≤ N → SoundBelow M ι θ Δ w K → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    (ihLow : ∀ j < n, ∀ N', j ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e → (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (ihSLow : ∀ j < n, ∀ K, j ≤ K → K ≤ N → SoundBelow M ι θ Δ w K → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    (hN : n < N)
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} {S : Expr} {v : Val}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cs : SetE θ O R S) {K : _root_.Nat} (hK : n < K) (hKN : K ≤ N)
    (sb : SoundBelow M ι θ Δ w K)
    (ev : (tie Oracle.exec w n).eval σ ρ S = .ok v) : SetRep M ι w K v (M.den ρ' S m) := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have ihS' : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m) :=
    ihS K (by omega) (by omega) (sb.mono (by omega))
  have fS : ∀ a, SetE θ O R a → ∀ va, (tie Oracle.exec w n).ev σ ρ a = .ok va → (tie Oracle.exec w n).force va = pure va :=
    fun a ca va ea => (ihS' σ m hs ρ ρ' a va hr ca ea).force _
  cases cs with
  | core ce => exact .inl (eval_rep h hι hw hv ihAny ih (ihS n (Nat.le_refl _) (by omega) ihLow) ihLow ihSLow hN hs hr ce ev)
  | @name _ _ x hxr hx hxR =>
    rcases hr.lookup hxr with ⟨-, -, hxO⟩ | ⟨v', u, h1, h2, r, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ |
      ⟨ps, d, ρ₀, _, h1, -, ⟨_, _, _, _, _, hps, -⟩, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ | ⟨_, _, _, -, -, -, -, -, -, hR⟩ |
      ⟨_, _, _, _, _, _, _, -, -, -, -, -, hR⟩ | ⟨_, _, -, -, hR⟩
    rotate_left 6
    · exact absurd hR hxR
    · exact absurd hR hxR
    · exact .inl (eval_rep h hι hw hv ihAny ih (ihS n (Nat.le_refl _) (by omega) ihLow) ihLow ihSLow hN hs hr (.name hxr hx hxO hxR) ev)
    · simp only [Ctx.eval, lookup_eq, hw, h1] at ev; cases ev
      rw [den, h2]; exact .inl r
    · simp only [Ctx.eval, lookup_eq, hw, h1] at ev
      rw [den, h2]; exact .inl (ih σ m hs ρ₀ ρ₀' d v r0 cd ev)
    · cases ps with
      | nil => exact absurd rfl hps
      | cons => simp [Ctx.eval, lookup_eq, hw, h1, undef, throw, throwThe, MonadExceptOf.throw] at ev
    · simp only [Ctx.eval, lookup_eq, hw, h1] at ev
      rw [den, h2]; exact ihS (K + 1) (by omega) hKN sb σ m hs ρ₀ ρ₀' d v r0 cd ev
    · exact absurd hR hxR
  | nat =>
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "Nat" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "Nat" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval, hl, tie_w, show w.vars.contains "Nat" = false by simpa using hv "Nat" (by simp),
      Bool.false_eq_true, ↓reduceIte, Ctx.constant] at ev
    cases ev
    rw [den, l2]; exact setRep_lazy rfl (memRep_nat h hι) fun _ => infinite_Nat h
  | int =>
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "Int" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "Int" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval, hl, tie_w, show w.vars.contains "Int" = false by simpa using hv "Int" (by simp),
      Bool.false_eq_true, ↓reduceIte, Ctx.constant] at ev
    cases ev
    rw [den, l2]; exact setRep_lazy rfl (memRep_int h hι) fun _ => infinite_Int h
  | string =>
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "STRING" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "STRING" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval, hl, tie_w, show w.vars.contains "STRING" = false by simpa using hv "STRING" (by simp),
      Bool.false_eq_true, ↓reduceIte, Ctx.constant] at ev
    cases ev
    rw [den, l2]; exact setRep_lazy rfl (memRep_string h) fun _ => infinite_String h
  | @subset _ _ a ca =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (by decide) ev fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact fS _ ca
    obtain ⟨va, ea, rfl⟩ := mapM_one e2
    rw [den_setOp (by decide) l2]
    exact subset_setRep h hι (ihS' σ m hs ρ ρ' a va hr ca ea) e3
  | @seq _ _ a ca =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (by decide) ev fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact fS _ ca
    obtain ⟨va, ea, rfl⟩ := mapM_one e2
    rw [den_setOp (by decide) l2]
    exact seq_setRep h hι (ihS' σ m hs ρ ρ' a va hr ca ea) e3
  | @funSet _ _ a b ca cb =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (by decide) ev fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact fS _ ca
      · exact fS _ cb
    obtain ⟨va, vb, ea, eb, rfl⟩ := mapM_two e2
    rw [den_setOp (by decide) l2]
    exact funSet_setRep h hι (ihS' σ m hs ρ ρ' a va hr ca ea) (ihS' σ m hs ρ ρ' b vb hr cb eb) e3
  | @setBin _ _ o a b ho ca cb =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (setBin_setOps ho) ev
      fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact fS _ ca
        · exact fS _ cb
    obtain ⟨va, vb, ea, eb, rfl⟩ := mapM_two e2
    rw [den_setOp (setBin_setOps ho) l2]
    have ra := ihS' σ m hs ρ ρ' a va hr ca ea
    have rb := ihS' σ m hs ρ ρ' b vb hr cb eb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact cup_setRep h hι ra rb e3
    · exact cap_setRep h hι (by omega) ra rb e3
    · exact setminus_setRep h hι (by omega) ra rb e3
  | @product _ _ args cargs =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (by decide) ev fun d hd => fS _ (cargs d hd)
    obtain ⟨hl, hv'⟩ := mapM_getElem e2
    rw [den_setOp (by decide) l2]
    exact product_setRep h hι (by simpa using hl) (fun i h1 h2 => by
      simp only [List.getElem_map]
      exact ihS' σ m hs ρ ρ' _ _ hr (cargs _ (List.getElem_mem _)) (hv' i (by omega)))
      (by rw [strict_product] at e3; exact e3)
  | @recordSet _ _ fs cfs =>
    simp only [Ctx.eval] at ev
    obtain ⟨fields, ef, ev⟩ := bind_ok ev
    obtain ⟨hl, hf⟩ := mapM_getElem ef
    have at_ : ∀ i (hi : i < fs.length), (tie Oracle.exec w n).ev σ ρ fs[i].2 = .ok (fields[i]'(hl ▸ hi)).2 ∧
        (fields[i]'(hl ▸ hi)).1 = fs[i].1 := fun i hi => by
      have e := hf i hi
      generalize fs[i] = p at e ⊢
      obtain ⟨f, d⟩ := p
      obtain ⟨u, eu, e⟩ := bind_ok e
      rw [← Except.ok.inj e]; exact ⟨eu, rfl⟩
    have hks : fields.map (fun f => M.str f.1) = fs.map (fun f => M.str f.1) :=
      List.ext_getElem (by simp [hl]) fun i h1 h2 => by simp only [List.getElem_map, (at_ i (by simpa using h2)).2]
    have r := recordSet_setRep h hι (Ss := fs.map fun fe => M.den ρ' fe.2 m) (by simp [hl])
      (fun i h1 h2 => by
        simp only [List.getElem_map]
        exact ihS' σ m hs ρ ρ' _ _ hr (cfs _ (List.getElem_mem _)) (at_ i (by simpa using h2)).1) ev
    rw [hks] at r
    rw [den]; simp only [denFields_eq, List.map_map]
    exact r
  | @ite _ _ p a b cp ca cb =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "IF" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "IF" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [op_if (tie Oracle.exec w n) hl] at ev
    rw [den_coreOp (show "IF" ∈ coreOps by decide) l2]
    rcases eg : guard ((tie Oracle.exec w n).ev σ ρ p) with _ | bp
    · rw [eg] at ev; cases ev
    rw [eg] at ev; simp only [bind, Except.bind] at ev
    unfold guard at eg; replace eg := soft_ok eg
    rcases ep : (tie Oracle.exec w n).ev σ ρ p with _ | vp
    · rw [ep] at eg; cases eg
    rw [ep] at eg; simp only [bind, Except.bind] at eg
    cases asBool_ok eg
    have rp := ih σ m hs ρ ρ' p _ hr cp ep
    show SetRep M ι w (K + 1) v (M.cond (M.den ρ' p m) (M.den ρ' a m) (M.den ρ' b m))
    rw [rp.2.2, ofVal_bool]
    cases bp
    · simp only [Bool.false_eq_true, ↓reduceIte] at ev ⊢
      rw [cond_neg not_holds_false]; exact ihS (K + 1) (by omega) hKN sb σ m hs ρ ρ' b v hr cb ev
    · simp only [↓reduceIte] at ev ⊢
      rw [cond_pos rfl]; exact ihS (K + 1) (by omega) hKN sb σ m hs ρ ρ' a v hr ca ev
  | @filter _ _ x s p hx hxR cs' cp =>
    simp only [Ctx.eval] at ev
    obtain ⟨S, eS, ev⟩ := bind_ok ev
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have rS := ihS' σ m hs ρ ρ' s S₀ hr cs' es
    rw [rS.force] at ef; cases ef
    rcases rS with rS | ⟨⟨L, rfl⟩, hL, mS, -⟩
    · exact .inl (binder_rep h hι ih hs hr nofun nofun hx hxR cs'.not_any cp rS ev)
    · unfold Ctx.binder Ctx.whole at ev
      simp only [hL, ↓reduceIte] at ev
      split at ev
      · exact absurd ev unknown_not_ok
      cases ev
      rw [den]
      exact setRep_lazy rfl (memRep_filter h hs hr hx hxR cp mS sb (by omega)) fun e => by simp [Lazy.infinite] at e

  | @unionMap _ _ y s b hy hyR cs' cb =>
    have harg : ∀ va, (tie Oracle.exec w n).ev σ ρ (.bind .map y s b) = .ok va →
        ∃ out, va = .set out ∧ SetsRep M ι w K out (M.den ρ' (.bind .map y s b) m) := fun va ea => by
      obtain rfl | ⟨n', rfl⟩ : n = 0 ∨ ∃ n', n = n' + 1 := by cases n <;> simp
      · simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
      change Val.canon <$> (tie Oracle.exec w n').eval σ ρ _ = .ok va at ea
      rcases e1 : (tie Oracle.exec w n').eval σ ρ (.bind .map y s b) with _ | v₀
      · rw [e1] at ea; cases ea
      rw [e1] at ea; cases ea
      obtain ⟨out, rfl, rs⟩ := map_setsRep h hι hr
        (fun ρ ρ' e v hr ce ee => ihSLow n' (by omega) K (by omega) (by omega) (sb.mono (by omega)) σ m hs ρ ρ' e v hr ce ee)
        hy hyR cs' cb e1
      exact setsRep_canon h rs
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "UNION" ∈ setOps by decide) ev fun d hd va ea => by
      simp only [List.mem_singleton] at hd; subst hd
      obtain ⟨out, rfl, -⟩ := harg va ea; rfl
    obtain ⟨va, ea, rfl⟩ := mapM_one e2
    obtain ⟨out, rfl, rs⟩ := harg va ea
    rw [den_setOp (show "UNION" ∈ setOps by decide) l2]
    exact union_setRep h hι rs (by rw [← e3]; unfold Ctx.strict; rfl)
  | @domMap _ _ x s body hx hxR cs' cb =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "DOMAIN" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "DOMAIN" = none := by rw [lookup_eq, hw, l1]
    have harg : ∀ vf, (tie Oracle.exec w n).ev σ ρ (.bind .fcn x s body) = .ok vf →
        Rep M ι vf (M.den ρ' (.bind .fcn x s body) m) ∨
          ∃ L, vf = .lazy (.fcn (.lazy L) x body ρ σ) ∧ SetRep M ι w (K + 1) (.lazy L) (M.den ρ' s m) := fun vf ef => by
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := by
        cases n with
        | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
        | succ j => exact ⟨j, rfl⟩
      change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) = .ok vf at ef
      rcases e5 : (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) with _ | v₀
      · rw [e5] at ef; cases ef
      rw [e5] at ef; cases ef
      simp only [Ctx.eval] at e5
      obtain ⟨S, eS, e5⟩ := bind_ok e5
      obtain ⟨S₀, es, ef⟩ := bind_ok eS
      have ihj : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
          (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m) :=
        fun σ m hs ρ ρ' e v hr ce ev => ihLow j (by omega) N (by omega) σ m hs ρ ρ' e v hr ce ev
      have rS := ihSLow j (by omega) (K + 1) (by omega) hKN sb σ m hs ρ ρ' s S₀ hr cs' es
      rw [rS.force] at ef; cases ef
      rcases rS with rS | rS
      · exact .inl (rep_canon h (binder_rep h hι (b := .fcn) ihj hs hr nofun nofun hx hxR cs'.not_any cb rS e5))
      · obtain ⟨⟨L, rfl⟩, -⟩ := id rS
        cases binder_fcn_lazy e5
        exact .inr ⟨_, by unfold Val.canon; rfl, .inr rS⟩
    simp only [Ctx.eval] at ev
    have hop : (tie Oracle.exec w n).op σ ρ "DOMAIN" [.bind .fcn x s body] =
        Ctx.op.strictOp (tie Oracle.exec w n) σ ρ "DOMAIN" [.bind .fcn x s body] := by
      unfold Ctx.op; rw [hl]; rfl
    rw [hop] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_vals (by decide) ev fun b hb vb eb => by
      simp only [List.mem_singleton] at hb; subst hb
      rcases harg vb eb with r | ⟨L, rfl, -⟩
      · exact force_ground _ r.1
      · rfl
    obtain ⟨vf, ef, rfl⟩ := mapM_one e2
    have e4 : (tie Oracle.exec w n).strict1 "DOMAIN" vf = .ok v := by rw [← e3]; unfold Ctx.strict; rfl
    rw [den_coreOp (show "DOMAIN" ∈ coreOps by decide) l2]
    simp only [List.map_cons, List.map_nil]
    rcases harg vf ef with r | ⟨L, rfl, rS⟩
    · rw [r.2.2]; exact .inl (domain_rep h ⟨r.1, r.2.1, rfl⟩ e4)
    · have : v = .lazy L := by
        unfold Ctx.strict1 Ctx.domain at e4; cases e4; rfl
      subst this
      show SetRep M ι w (K + 1) _ (M.DOMAIN _)
      rw [den, holds_eq.1 (h.DOMAIN _ _)]
      exact rS
  | letIn hx hxR cd cb =>
    rename_i x d body
    simp only [Ctx.eval, List.isEmpty_nil, ↓reduceIte] at ev
    rw [den]; simp only [List.isEmpty_nil, ↓reduceIte]
    exact ihS (K + 1) (by omega) hKN sb σ m hs _ _ body v (.expr hx hxR cd hr hr) cb ev
  | letSet hx hxR cd cb =>
    rename_i x d body
    simp only [Ctx.eval, List.isEmpty_nil, ↓reduceIte] at ev
    rw [den]; simp only [List.isEmpty_nil, ↓reduceIte]
    exact ihS (K + 1) (by omega) hKN sb σ m hs _ _ body v (.setExpr hx hxR cd hr hr) cb ev
  | @letOp _ _ x ps d body hx hps hp hpR hfo cd cb =>
    have hne : ps.isEmpty = false := by cases ps; exact absurd rfl hps; rfl
    simp only [Ctx.eval, hne, Bool.false_eq_true, ↓reduceIte] at ev
    rw [den]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ihS (K + 1) (by omega) hKN sb σ m hs _ _ body v
      (.op hx hps hp hpR (ks := θ x) (kf := θ x) (fun _ h => ⟨h, h⟩) hfo (.inl fun _ _ => rfl) (.of_core cd) hr hr) cb ev
  | @prime _ _ e ce =>
    have l := hr.lookup_op (show "'" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "'" = none := by rw [lookup_eq, hw, l.1]
    simp only [Ctx.eval] at ev
    rw [op_prime _ hl] at ev
    obtain ⟨cur, nxt, p⟩ := σ
    obtain ⟨hp, -, hnxt⟩ := hs
    cases p
    · simp only [St.primed, St.cur, St.nxt, Bool.false_eq_true, ↓reduceIte] at ev
      rw [den, l.2]
      show SetRep M ι w (K + 1) v (M.prime (M.den ρ' e) m)
      have hmp : m.primed = false := by cases e : m.primed; rfl; exact absurd (hp e) (by simp)
      unfold prime; rw [hmp]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ihS (K + 1) (by omega) hKN sb (.mk cur nxt true) { m with cur := m.nxt, primed := true }
        ⟨fun _ => rfl, fun x v' hx => ?_, fun h => by cases h⟩ ρ ρ' e v hr ce ev
      simp only [↓reduceIte, Option.bind_eq_some_iff] at hx
      obtain ⟨t, ht, hx⟩ := hx
      exact hnxt rfl t ht x v' hx
    · simp [St.primed, undef, throw, throwThe, MonadExceptOf.throw] at ev
  | @unionEnum _ _ bs cbs =>
    have harg : ∀ va, (tie Oracle.exec w n).ev σ ρ (.op "{}" bs) = .ok va →
        ∃ out, va = .set out ∧ SetsRep M ι w K out (M.den ρ' (.op "{}" bs) m) := fun va ea => by
      obtain rfl | ⟨n', rfl⟩ : n = 0 ∨ ∃ n', n = n' + 1 := by cases n <;> simp
      · simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
      change Val.canon <$> (tie Oracle.exec w n').eval σ ρ _ = .ok va at ea
      rcases e1 : (tie Oracle.exec w n').eval σ ρ (.op "{}" bs) with _ | v₀
      · rw [e1] at ea; cases ea
      rw [e1] at ea; cases ea
      have ihB : ∀ e v, SetE θ O R e → (tie Oracle.exec w n').ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m) :=
        fun e v ce ee => ihSLow n' (by omega) K (by omega) (by omega) (sb.mono (by omega)) σ m hs ρ ρ' e v hr ce ee
      obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "{}" ∈ setOps by decide) e1
        fun d hd vd ed => (ihB d vd (cbs d hd) ed).force _
      obtain ⟨hl, hv'⟩ := mapM_getElem e2
      rw [den_setOp (show "{}" ∈ setOps by decide) l2]
      have e3' : (tie Oracle.exec w n').mkSet vs = .ok v₀ := by rw [← e3]; unfold Ctx.strict; rfl
      have hmem : ∀ Y, M.holds (M.mem Y (M.op "{}" (bs.map (M.den ρ' · m)))) ↔ Y ∈ bs.map (M.den ρ' · m) :=
        fun Y => holds_mem_enum h
      obtain ⟨out, rfl, rs⟩ := mkSet_setsRep h hι (X := M.op "{}" (bs.map (M.den ρ' · m)))
        (fun v hvs => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvs
          exact ⟨_, (hmem _).2 (List.mem_map_of_mem (List.getElem_mem (by omega))),
            ihB _ _ (cbs _ (List.getElem_mem (by omega))) (hv' i (by omega))⟩)
        (fun Y hY => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 ((hmem Y).1 hY)
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
          exact ⟨_, List.getElem_mem (by omega), ihB _ _ (cbs _ (List.getElem_mem _)) (hv' i hi)⟩) e3'
      exact setsRep_canon h rs
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "UNION" ∈ setOps by decide) ev fun d hd va ea => by
      simp only [List.mem_singleton] at hd; subst hd
      obtain ⟨out, rfl, -⟩ := harg va ea; rfl
    obtain ⟨va, ea, rfl⟩ := mapM_one e2
    obtain ⟨out, rfl, rs⟩ := harg va ea
    rw [den_setOp (show "UNION" ∈ setOps by decide) l2]
    exact union_setRep h hι rs (by rw [← e3]; unfold Ctx.strict; rfl)
  | @unionSet _ _ a ca =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "UNION" ∈ setOps by decide) ev fun d hd va ea => by
      simp only [List.mem_singleton] at hd; subst hd
      exact (ihS' σ m hs ρ ρ' d va hr ca ea).force _
    obtain ⟨va, ea, rfl⟩ := mapM_one e2
    rw [den_setOp (show "UNION" ∈ setOps by decide) l2]
    exact union_setE_rep h hι (ihS' σ m hs ρ ρ' a va hr ca ea) (by rw [← e3]; unfold Ctx.strict; rfl)
  | @mapApp _ _ x s body a hx hxR cs' cb hself ca =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
    rcases op_shape (tie Oracle.exec w n) (σ := σ) (args := [.bind .fcn x s body, a]) hl (by decide) with
      e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_app ev
    obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
    have e4 : (tie Oracle.exec w n).app vf va = .ok v := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
    have ra := ih σ m hs ρ ρ' a va hr ca ea
    simp only [List.map_cons, List.map_nil]
    show SetRep M ι w (K + 1) v (M.fapply _ _)
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := by
      cases n with
      | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
      | succ j => exact ⟨j, rfl⟩
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) = .ok vf at ef
    rcases e5 : (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) with _ | v₀
    · rw [e5] at ef; cases ef
    rw [e5] at ef; cases ef
    simp only [Ctx.eval] at e5
    obtain ⟨S, eS, e5⟩ := bind_ok e5
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have ihj : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
        (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w (K + 1) v (M.den ρ' e m) :=
      fun σ m hs ρ ρ' e v hr ce ev => ihSLow j (by omega) (K + 1) (by omega) hKN sb σ m hs ρ ρ' e v hr ce ev
    have rS := ihSLow j (by omega) (K + 1) (by omega) hKN sb σ m hs ρ ρ' s S₀ hr cs' es
    rw [rS.force] at ef; cases ef
    rcases rS with rS | ⟨⟨L, rfl⟩, hL, mS, -⟩
    · obtain ⟨gS, wS, eS'⟩ := rS
      cases gS with
      | @set l gl =>
        have hl' : ∀ u ∈ l, Ground u ∧ M.Wf ι u := fun u hu => ⟨gl u hu, wf_set.1 wS u hu⟩
        have e5' := e5
        unfold Ctx.binder at e5'
        simp only at e5'
        obtain ⟨g, eg, e6⟩ := bind_ok e5'
        obtain ⟨hk, hv⟩ := mapM_pair eg
        obtain rfl := mkFcn_fcn e6
        have hkl : ∀ p ∈ g, p.1 ∈ l := fun p hp => hk ▸ List.mem_map_of_mem hp
        refine app_keyed_setRep h hι (fun p hp => hl' _ (hkl p hp)) (fun p hp => ?_) ra e4
        simp only [den]
        rw [eS', ofVal_set, Fcn_apply h ((holds_mem_enum h).2 (List.mem_map_of_mem (hkl p hp)))]
        exact ihj σ m hs _ _ body p.2 (.val hx hxR ⟨(hl' _ (hkl p hp)).1, (hl' _ (hkl p hp)).2, rfl⟩ hr) cb
          (soft_ok (hv p hp))
      | _ => simp [Ctx.binder, Val.isSet, unknown, throw, throwThe, MonadExceptOf.throw] at e5
    · cases binder_fcn_lazy e5
      exact map_app_setRep h hs hr ihj hx hxR cb hself (fun n hn => mS n (by omega)) ra (by unfold Val.canon at e4; exact e4)
  | @recApp _ _ fs a cfs ca =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
    rcases op_shape (tie Oracle.exec w n) (σ := σ) (args := [.record fs, a]) hl (by decide) with
      e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_app ev
    obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
    have e4 : (tie Oracle.exec w n).app vf va = .ok v := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
    have ra := ih σ m hs ρ ρ' a va hr ca ea
    simp only [List.map_cons, List.map_nil]
    show SetRep M ι w (K + 1) v (M.fapply _ _)
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := by
      cases n with
      | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
      | succ j => exact ⟨j, rfl⟩
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.record fs) = .ok vf at ef
    rcases e5 : (tie Oracle.exec w j).eval σ ρ (.record fs) with _ | v₀
    · rw [e5] at ef; cases ef
    rw [e5] at ef; cases ef
    have ihj : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
        (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w (K + 1) v (M.den ρ' e m) :=
      fun σ m hs ρ ρ' e v hr ce ev => ihSLow j (by omega) (K + 1) (by omega) hKN sb σ m hs ρ ρ' e v hr ce ev
    simp only [Ctx.eval] at e5
    obtain ⟨g, eg, e6⟩ := bind_ok e5
    obtain ⟨vs', evs, rfl⟩ := mapM_keyed (k := fun (fe : _root_.String × Expr) => Val.str fe.1)
      (f := fun fe => part ((tie Oracle.exec w j).ev σ ρ fe.2)) eg
    obtain ⟨hlen, hget⟩ := mapM_getElem evs
    have hk : ∀ p ∈ (fs.map fun fe => Val.str fe.1).zip vs', Ground p.1 ∧ M.Wf ι p.1 := fun p hp => by
      obtain ⟨f, -, e⟩ := List.mem_map.1 (List.of_mem_zip hp).1
      rw [← e]; exact ⟨.str _, by rw [Wf] <;> simp⟩
    have nd := mkFcn_nodup h hι rfl hk e6
    obtain rfl := mkFcn_fcn e6
    have hkeys : (((fs.map fun fe => Val.str fe.1).zip vs').map fun p => M.ofVal ι p.1) = fs.map fun fe => M.str fe.1 := by
      rw [show (fun p : Val × Val => M.ofVal ι p.1) = M.ofVal ι ∘ Prod.fst from rfl, ← List.map_map,
        List.map_fst_zip (by simp [hlen])]
      simp
    rw [hkeys] at nd
    refine app_keyed_setRep h hι hk (fun p hp => ?_) ra e4
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    have hi' : i < fs.length := by simpa [hlen] using hi
    simp only [List.getElem_zip, List.getElem_map, ofVal_str]
    simp only [den]
    rw [record_fapply h nd hi']
    exact ihj σ m hs ρ ρ' fs[i].2 _ hr (cfs _ (List.getElem_mem hi')) (soft_ok (hget i hi'))
  | @tupleApp _ _ bs a cbs ca =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    have ⟨t1, t2⟩ := hr.lookup_core (show "<<>>" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
    rcases op_shape (tie Oracle.exec w n) (σ := σ) (args := [.op "<<>>" bs, a]) hl (by decide) with
      e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_app ev
    obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
    have e4 : (tie Oracle.exec w n).app vf va = .ok v := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
    have ra := ih σ m hs ρ ρ' a va hr ca ea
    simp only [List.map_cons, List.map_nil]
    show SetRep M ι w (K + 1) v (M.fapply _ _)
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := by
      cases n with
      | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
      | succ j => exact ⟨j, rfl⟩
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.op "<<>>" bs) = .ok vf at ef
    rcases e5 : (tie Oracle.exec w j).eval σ ρ (.op "<<>>" bs) with _ | v₀
    · rw [e5] at ef; cases ef
    rw [e5] at ef; cases ef
    have hlt : (tie Oracle.exec w j).lookup ρ "<<>>" = none := by rw [lookup_eq, hw, t1]
    simp only [Ctx.eval] at e5
    rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := bs) hlt (by decide) with
      e1' | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1'] at e5
    have ihj : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
        (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w (K + 1) v (M.den ρ' e m) :=
      fun σ m hs ρ ρ' e v hr ce ev => ihSLow j (by omega) (K + 1) (by omega) hKN sb σ m hs ρ ρ' e v hr ce ev
    obtain ⟨vs', e6, e7⟩ := strictOp_vals (by decide) e5 fun b hb vb eb => (ihj σ m hs ρ ρ' b vb hr (cbs b hb) eb).force _
    have er : v₀ = Manyanlib.Ref.tuple vs' := by
      unfold Ctx.strict at e7; simp only [pure, Except.pure] at e7; exact (Except.ok.inj e7).symm
    subst er
    obtain ⟨hlen, hget⟩ := mapM_getElem e6
    unfold Manyanlib.Ref.tuple at e4
    refine app_keyed_setRep h hι (fun p hp => ?_) (fun p hp => ?_) ra e4
    · obtain ⟨i, -, e⟩ := List.mem_map.1 (List.of_mem_zip hp).1
      rw [← e]; exact ⟨(rep_int (M := M) (ι := ι) _).1, (rep_int (M := M) (ι := ι) _).2.1⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
      have hi' : i < vs'.length := by simpa using hi
      have hib : i < bs.length := hlen ▸ hi'
      simp only [List.getElem_zip, List.getElem_map, List.getElem_range, ofVal_int]
      rw [den_coreOp (show "<<>>" ∈ coreOps by decide) t2]
      show SetRep M ι w (K + 1) vs'[i] (M.fapply (M.tuple (bs.map fun b => M.den ρ' b m)) (M.ofInt ((i + 1 : _root_.Nat) : _root_.Int)))
      rw [tuple_eq h, show (((i + 1 : _root_.Nat) : _root_.Int)) = (i : _root_.Int) + 1 by omega, seqOf_apply h (by simpa using hib)]
      simp only [List.getElem_map]
      exact ihj σ m hs ρ ρ' bs[i] vs'[i] hr (cbs _ (List.getElem_mem hib)) (hget i hib)
  | @call _ _ o args ho hargs hlam hka hoR =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    simp only [Ctx.eval] at ev
    rcases hr.lookup (hr.ops o ho) with ⟨-, -, hn⟩ | ⟨v', u, h1, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, -⟩ |
      ⟨ps, d, ρ₀, G, h1, h2, hb, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, -⟩ | ⟨_, _, ρ₀, h1, -⟩ |
      ⟨_, _, y₀, a₀, b₀, ρ₀, _, h1, -⟩ | ⟨_, _, -, -, hJ⟩
    rotate_left 4
    · have hl : c.lookup ρ o = some (.expr d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · have hl : c.lookup ρ o = some (.expr (.name "$self") ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · have hl : c.lookup ρ o = some (.expr (natRec o y₀ a₀ b₀) ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · exact absurd hJ hoR
    · exact absurd ho hn
    · have hl : c.lookup ρ o = some (.val v') := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · have hl : c.lookup ρ o = some (.expr d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · have hl : c.lookup ρ o = some (.op ps d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp only at ev
      split at ev
      · simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
      rename_i hlen
      obtain ⟨_, _, _, cd, r1, e⟩ := hr.callBound (O' := Oracle.exec) (n := n) hw hargs hlam hka h2 hb
        (by simpa using hlen)
      subst hc
      rcases e with e | ⟨-, hrc, i, T, H, hG, hf, hvs⟩
      · rw [e]
        exact ihS (K + 1) (by omega) hKN sb σ m hs _ _ d v r1 cd.setE ev
      · cases hso : θ.sets o
        · exact .inl (staged_call ihAny hN hs (cd.core hso) ev hG hf hvs)
        · have sb' : SoundBelow M ι θ Δ w (n + 1) := fun j hj => by
            rcases Nat.lt_or_ge j n with hjn | hjn
            · exact ihLow j hjn
            · obtain rfl : j = n := by omega
              exact ihAny
          exact (staged_pinned h hw (fun N' hN' {O R} σ m hs ρ ρ' e v hr cf ev => finSet_pinned h hι hw hv n sb' hs hr hN' cf ev)
            hN hs (cd.fin hso hrc.1) ev hG hf hvs).setRep h hι
/-- Where ref's evaluator gives a value of an expression of the fragment,
with its names bound to values, every model of TLAPS's axioms gives the
expression that value; of a set expression, the set. By induction on
depth: a recursive function's values are its body's, deeper. -/
theorem ev_both (n : _root_.Nat) :
    (∀ (N : _root_.Nat) (O R : List _root_.String) (σ : St) (m : Moment U), StRep M ι σ m →
      ∀ (ρ : Env) (ρ' : Scope U) (e : Expr) (v : Val), EnvRep M ι θ Δ w N O R ρ ρ' → n ≤ N → Core θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m)) ∧
    (∀ (N K : _root_.Nat) (O R : List _root_.String) (σ : St) (m : Moment U), StRep M ι σ m →
      ∀ (ρ : Env) (ρ' : Scope U) (e : Expr) (v : Val), EnvRep M ι θ Δ w N O R ρ ρ' → n ≤ K → K ≤ N →
      SoundBelow M ι θ Δ w K → SetE θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m)) := by
  induction n using Nat.strongRecOn with
  | _ n IH =>
  match n, IH with
  | 0, _ =>
    exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ ev => by simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev => by simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev⟩
  | n + 1, IH =>
    have ihLow : SoundBelow M ι θ Δ w n := fun j hj N' hj' {O R} σ m hs ρ ρ' e v hr ce ev =>
      (IH j (by omega)).1 N' O R σ m hs ρ ρ' e v hr hj' ce ev
    refine ⟨fun N O R σ m hs ρ ρ' e v hr hN ce ev => ?_, fun N K O R σ m hs ρ ρ' e v hr hK hN sb cs ev => ?_⟩
    all_goals
      have ih : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
          (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m) :=
        fun {O R} σ m hs ρ ρ' e v hr ce ev => (IH n (by omega)).1 N O R σ m hs ρ ρ' e v hr (by omega) ce ev
      have ihAny : ∀ N', n ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N' O R ρ ρ' →
          Core θ O R e → (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m) :=
        fun N' hN' {O R} σ m hs ρ ρ' e v hr ce ev => (IH n (by omega)).1 N' O R σ m hs ρ ρ' e v hr hN' ce ev
      have ihS : ∀ K, n ≤ K → K ≤ N → SoundBelow M ι θ Δ w K → ∀ {O R} σ m, StRep M ι σ m →
          ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
          (tie Oracle.exec w n).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m) :=
        fun K hK hKN sb {O R} σ m hs ρ ρ' e v hr cs ev =>
          (IH n (by omega)).2 N K O R σ m hs ρ ρ' e v hr hK hKN sb cs ev
      have ihSLow : ∀ j < n, ∀ K, j ≤ K → K ≤ N → SoundBelow M ι θ Δ w K → ∀ {O R} σ m, StRep M ι σ m →
          ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
          (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m) :=
        fun j hj K hK hKN sb {O R} σ m hs ρ ρ' e v hr cs ev =>
          (IH j (by omega)).2 N K O R σ m hs ρ ρ' e v hr hK hKN sb cs ev
      change Val.canon <$> (tie Oracle.exec w n).eval σ ρ e = .ok v at ev
      rcases e1 : (tie Oracle.exec w n).eval σ ρ e with _ | v₀
      · rw [e1] at ev; cases ev
      rw [e1] at ev; cases ev
    · exact rep_canon h (eval_rep h hι hw hv ihAny ih (ihS n (Nat.le_refl _) (by omega) ihLow) ihLow ihSLow (by omega) hs hr ce e1)
    · rcases eval_set_rep h hι hw hv ihAny ih ihS ihLow ihSLow (by omega) hs hr cs (by omega) hN sb e1 with
        r | ⟨⟨L, rfl⟩, hL, r, hi⟩
      · exact .inl (rep_canon h r)
      · exact .inr ⟨⟨L, by unfold Val.canon; rfl⟩, by unfold Val.canon; exact hL, by unfold Val.canon; exact r,
          by unfold Val.canon; exact hi⟩

theorem ev_sound {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {ρ : Env} {ρ' : Scope U} {e : Expr} {v : Val} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hN : n ≤ N) (ce : Core θ O R e)
    (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) : Rep M ι v (M.den ρ' e m) :=
  (ev_both h hι hw hv n).1 N O R σ m hs ρ ρ' e v hr hN ce ev

/-- `UNCHANGED v` where ref answers, for `v` the subscript of `[A]_v` or
`<<A>>_v`: of the fragment, or one of `Nat`, `Int` and `STRING`. -/
theorem unchanged_sub {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {ρ : Env} {ρ' : Scope U} {v : Expr} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hN : n ≤ N)
    (cv : Core θ O R v ∨ ∃ x ∈ ["Nat", "Int", "STRING"], v = .name x) {b : Bool}
    (eb : (tie Oracle.exec w n).unchanged σ ρ v = .ok b) :
    M.eq (M.prime (M.den ρ' v) m) (M.den ρ' v m) = if b then M.TRUE else M.FALSE := by
  rcases cv with cv | ⟨x, hx, rfl⟩
  · rw [(unchanged_rep h hι hw hs hr cv (fun _ _ hs' _ e' => ev_sound h hι hw hv hs' hr hN cv e') eb).2.2, ofVal_bool]
  · rw [(unchanged_builtin h hι hw hv hs hr hx eb).2.2, ofVal_bool]

/-- A set expression's value stands for the set, as `\in` asks of it at
depths to the one it is evaluated at. -/
theorem ev_set_sound {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U}
    (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} {e : Expr} {v : Val} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (hN : n ≤ N) (cs : SetE θ O R e) (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) : SetRep M ι w n v (M.den ρ' e m) :=
  (ev_both h hι hw hv n).2 N n O R σ m hs ρ ρ' e v hr (Nat.le_refl _) hN
    (fun j _ N' hj' {_ _} σ m hs ρ ρ' e v hr ce ev => (ev_both h hι hw hv j).1 N' _ _ σ m hs ρ ρ' e v hr hj' ce ev)
    cs ev

omit h hι hw hv in
theorem mem_of_lookup {α} {l : List (_root_.String × α)} {x : _root_.String} {a : α} (e : l.lookup x = some a) :
    (x, a) ∈ l := by
  induction l with
  | nil => cases e
  | cons p l ih =>
    obtain ⟨y, b⟩ := p
    by_cases hx : x = y
    · subst hx; simp [List.lookup] at e; subst e; exact .head _
    · have : (x == y) = false := by simp [hx]
      simp only [List.lookup, this] at e
      exact .tail _ (ih e)

/-- The moment of a step from `s` to `t`: each variable's value in each. -/
noncomputable def moment (M : Model U) (ι : _root_.String → U) (s t : State) : Moment U where
  cur x := ((s.lookup x).map (M.ofVal ι)).getD M.default
  nxt x := ((t.lookup x).map (M.ofVal ι)).getD M.default

omit hw in
/-- Where ref (`sem Oracle.exec`) gives a value of an expression of the
fragment at a step from `s` to `t`, or in `s` alone, states of the module's variables,
every model of TLAPS's axioms gives the expression, its definitions the
module's, that value at the step: an action ref finds TRUE holds in
every model, one it finds FALSE in none. -/
theorem sem_sound {OD RD : List _root_.String} {n : _root_.Nat} (hD : DefsRep M ι θ w.defs n Δ' OD RD) {s : State}
    {t : Option State} (hs : ∀ p ∈ s, p.1 ∈ w.vars ∧ Ground p.2 ∧ M.Wf ι p.2)
    (ht : ∀ t' ∈ t, ∀ p ∈ t', p.1 ∈ w.vars ∧ Ground p.2 ∧ M.Wf ι p.2)
    {e : Expr} (ce : Core θ OD RD e) {v : Val}
    (ev : Ref.sem Oracle.exec w n (.mk s t false) [] e = .ok v) :
    Rep M ι v (M.den Δ' e (M.moment ι s (t.getD s))) := by
  have rep : ∀ (r : State), (∀ p ∈ r, p.1 ∈ w.vars ∧ Ground p.2 ∧ M.Wf ι p.2) → ∀ x v, r.lookup x = some v →
      Rep M ι v (((r.lookup x).map (M.ofVal ι)).getD M.default) := fun r hr x v e => by
    have := hr _ (mem_of_lookup e)
    rw [e]; exact ⟨this.2.1, this.2.2, rfl⟩
  exact ev_sound h hι (Δ := w.defs) rfl hv (n := n) (N := n) (σ := .mk s t false) (m := M.moment ι s (t.getD s))
    ⟨fun e => (by cases e), fun x v e => rep s hs x v (by simpa using e),
      fun _ t' et x v e => by subst et; exact rep t' (ht t' rfl) x v e⟩
    (.nil hD) (Nat.le_refl _) ce ev
end

end Manyanlib.Ref.Spec.Model
