import Ref.Spec.Binders
import Ref.Spec.Lazy
import Ref.Mono

/-!
# Ref's evaluator, in every model

Where ref's evaluator gives a value of an expression of a fragment
(`Core`), every model of TLAPS's axioms gives the expression, as `den`
means it, that value (`ev_sound`), its state standing for the moment
(`StRep`) and the module's definitions for their meanings (`DefsRep`).
The fragment: literals, `BOOLEAN`, state variables, primed or not, and
`UNCHANGED e`; names bound to values or to definitions, the module's or
`LET x == d`; operators, the module's or `LET F(x, ...) == d`, applied to
expressions; `IF`, `~`, `/\`, `\/`, `=>`, `<=>`, `=`, `#`, `\in`, `\notin` and
`\subseteq` (of `Nat`, `Int`, `SUBSET`, `Seq`, `[A -> B]`, `\X` and
record sets too), `\subseteq`, `\subset`, `\supseteq`, `\supset`,
`\cup`, `\cap`, `\`, `UNION`, `{...}`, `<<...>>`, `a..b`, `DOMAIN`, `f[a]`,
`+`, `-`, `*`, `\div`, `%`, `<`, `<=`, `>`, `>=`, unary `-`; `Len`, `Head`,
`Tail`, `\o`, `Append`, `SubSeq`, `Cardinality`, `^`; over a set, `\A`, `\E`, `CHOOSE`,
`{x \in S : P}`, `{e : x \in S}` and `[x \in S |-> e]`; records
`[h1 |-> e1, ...]`; `[f EXCEPT ![k]... = e, ...]`, `@` in `e`; and `CASE`,
with `OTHER` or not. `sem_sound` states it at a step between two states.
-/
namespace Ref.Spec.Model
open Ref

variable {U : Type _} {M : Model U} {ι : _root_.String → U} {Δ : Env} {Δ' : Scope U} (h : M.Axioms)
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
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨f, rest⟩⟩⟩⟩
  all_goals first
    | (left; rfl)
    | (right; left; exact ⟨_, _, _, rfl, rfl, rfl⟩)
    | (right; right; left; exact ⟨_, _, by decide, rfl, rfl⟩)
    | (right; right; right; exact ⟨_, _, by decide, rfl, rfl⟩)

omit h in
theorem op_prime (c : Ctx) {σ ρ e} (hl : c.lookup ρ "'" = none) :
    c.op σ ρ "'" [e] = if σ.primed then undef "a primed expression primed again"
      else c.ev (.mk σ.cur σ.nxt true) ρ e := by
  unfold Ctx.op; rw [hl]; rfl

omit h in
theorem op_unchanged (c : Ctx) {σ ρ e} (hl : c.lookup ρ "UNCHANGED" = none) :
    c.op σ ρ "UNCHANGED" [e] = (do .bool <$> c.unchanged σ ρ e) := by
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
  "$self" :: "'" :: "UNCHANGED" :: "Nat" :: "Int" :: "SUBSET" :: "Seq" :: "->" :: "\\X" :: coreOps ++ prelude.map (·.1)

omit h in
theorem reserved_of_core {o : _root_.String} (ho : o ∈ coreOps) : o ∈ reserved := by simp [reserved, ho]

omit h in
theorem core_not_prelude : ∀ o ∈ coreOps, o ∉ prelude.map (·.1) := by decide

omit h in
theorem preludeScope_none {o : _root_.String} (ho : o ∉ prelude.map (·.1)) : M.preludeScope.lookup o = none := by
  unfold Model.preludeScope Model.scopeOf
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
  [("Head", 1), ("Tail", 1), ("\\o", 2), ("Append", 2), ("SubSeq", 3), ("Cardinality", 1), ("^", 2)]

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
  | _, _ => M.default

omit h in
theorem preludeScope_pre {o : _root_.String} {k : _root_.Nat} (ho : (o, k) ∈ preOps) :
    ∃ ps ρ₀ d, M.preludeScope.lookup o = some (.op fun as => M.den (M.bindParams ps as ++ ρ₀) d) ∧
      ∀ (As : List (Exp U)) m, As.length = k → M.den (M.bindParams ps (As.map .exp) ++ ρ₀) d m =
        M.preludeOp o (As.map (· m)) := by
  simp only [preOps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ho
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals refine ⟨_, _, _, by simp only [Model.preludeScope, Model.scopeOf, prelude, List.foldl, List.lookup]; rfl, ?_⟩
  · intro As m hl; match As, hl with | [_], _ => rfl
  · intro As m hl; match As, hl with | [_], _ => rfl
  · intro As m hl; match As, hl with | [_, _], _ => rfl
  · intro As m hl; match As, hl with | [_, _], _ => rfl
  · intro As m hl; match As, hl with | [_, _, _], _ => rfl
  · intro As m hl; match As, hl with | [_], _ => rfl
  · intro As m hl; match As, hl with | [_, _], _ => rfl

omit h in
theorem strict_in (c : Ctx) (a b : Val) : c.strict "\\in" [a, b] = .bool <$> c.mem a b := by
  unfold Ctx.strict; rfl

omit h in
theorem strict_notin (c : Ctx) (a b : Val) : c.strict "\\notin" [a, b] = .bool <$> (! ·) <$> c.mem a b := by
  unfold Ctx.strict; rfl

/-- The operators of sets ref may keep unevaluated. -/
def setOps : List _root_.String := ["SUBSET", "Seq", "->", "\\X"]

omit h in
theorem op_set (c : Ctx) {σ ρ o args} (hl : c.lookup ρ o = none) (ho : o ∈ setOps) :
    c.op σ ρ o args = Ctx.op.strictOp c σ ρ o args := by
  simp only [setOps, List.mem_cons, List.not_mem_nil, or_false] at ho
  unfold Ctx.op; rw [hl]
  rcases ho with rfl | rfl | rfl | rfl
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
for its element, under a prime the next state's; and a name no variable
(`vars`) the next moment keeps. -/
def StRep (M : Model U) (ι : _root_.String → U) (vars : List _root_.String) : St → Moment U → Prop
  | .mk cur nxt p, m => p = m.primed ∧
    (∀ x v, (if p then nxt.bind (·.lookup x) else cur.lookup x) = some v → Rep M ι v (m.cur x)) ∧
    (∀ t, nxt = some t → ∀ x v, t.lookup x = some v → Rep M ι v (m.nxt x)) ∧
    (∀ x, x ∉ vars → m.nxt x = m.cur x)

mutual
/-- The expressions the theorem covers, with `O` the operators in scope
and `R` the recursive functions (`f[x \in S] == e`, `f` applied in `e`):
literals, names (`BOOLEAN`, or bound to values or definitions, not
operators), the operators `coreOps`, operators defined by `LET` applied
to expressions, and the binders over a set but recursive functions and
`SelectSeq`; `\A`, `\E`, `CHOOSE` and `{e : x \in S}` over set
expressions too. A name bound is no recursive function's, as TLA⁺ has no
name bound twice. -/
inductive Core : List _root_.String → List _root_.String → Expr → Prop
  | bool {O R} (b : Bool) : Core O R (.bool b)
  | int {O R} (k : _root_.Int) : Core O R (.int k)
  | str {O R} (s : _root_.String) : Core O R (.str s)
  | name {O R x} : x ∉ reserved → x ∉ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"] → x ∉ O → Core O R (.name x)
  | op {O R o} {args : List Expr} : o ∈ coreOps → (∀ a ∈ args, Core O R a) → Core O R (.op o args)
  | call {O R o} {args : List Expr} : o ∈ O → (∀ a ∈ args, Core O R a) → Core O R (.op o args)
  | bind {O R} {b : Binder} {x : _root_.String} {s body : Expr} : b ≠ .recfcn → b ≠ .select → x ∉ reserved →
      x ∉ R → Core O R s → Core O R body → Core O R (.bind b x s body)
  | quant {O R} {b : Binder} {x : _root_.String} {s body : Expr} : (b = .all ∨ b = .ex ∨ b = .choose ∨ b = .map) →
      x ∉ reserved → x ∉ R → SetE O R s → Core O R body → Core O R (.bind b x s body)
  | letIn {O R} {x : _root_.String} {d body : Expr} : x ∉ reserved → x ∉ R → Core O R d → Core O R body →
      Core O R (.letIn x [] d body)
  | letSet {O R} {x : _root_.String} {d body : Expr} : x ∉ reserved → x ∉ R → SetE O R d → Core (x :: O) R body →
      Core O R (.letIn x [] d body)
  | prime {O R e} : Core O R e → Core O R (.op "'" [e])
  | unchanged {O R e} : Core O R e → Core O R (.op "UNCHANGED" [e])
  | memSet {O R o a S} : (o = "\\in" ∨ o = "\\notin" ∨ o = "\\subseteq") → Core O R a → SetE O R S →
      Core O R (.op o [a, S])
  | pre {O R o} {args : List Expr} : (o, args.length) ∈ preOps → (∀ a ∈ args, Core O R a) → Core O R (.op o args)
  | letOp {O R} {x : _root_.String} {ps : List _root_.String} {d body : Expr} : x ∉ reserved → ps ≠ [] →
      (∀ p ∈ ps, p ∉ reserved) → (∀ p ∈ ps, p ∉ R) → Core O R d → Core (x :: O) R body → Core O R (.letIn x ps d body)
  | record {O R} {fs : List (_root_.String × Expr)} : (∀ fe ∈ fs, Core O R fe.2) → Core O R (.record fs)
  | except {O R} {f : Expr} {us : List (List Expr × Expr)} : "@" ∉ R → Core O R f → (∀ q ∈ us, ∀ k ∈ q.1, Core O R k) →
      (∀ q ∈ us, Core O R q.2) → Core O R (.except f us)
  | case {O R} {arms : List (Expr × Expr)} {other : Option Expr} : (∀ a ∈ arms, Core O R a.1) →
      (∀ a ∈ arms, Core O R a.2) → (∀ o ∈ other, Core O R o) → Core O R (.case arms other)

/-- The set expressions ref may keep unevaluated, of leaves `Core`: `Nat`,
`Int`, `SUBSET`, `Seq`, `[A -> B]` of `A` a leaf, `\X`, record sets, and
names, of definitions of set expressions too. -/
inductive SetE : List _root_.String → List _root_.String → Expr → Prop
  | core {O R e} : Core O R e → SetE O R e
  | name {O R x} : x ∉ reserved → x ∉ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"] → x ∉ R → SetE O R (.name x)
  | nat {O R} : SetE O R (.name "Nat")
  | int {O R} : SetE O R (.name "Int")
  | subset {O R a} : SetE O R a → SetE O R (.op "SUBSET" [a])
  | seq {O R a} : SetE O R a → SetE O R (.op "Seq" [a])
  | funSet {O R a b} : Core O R a → SetE O R b → SetE O R (.op "->" [a, b])
  | product {O R} {args : List Expr} : (∀ a ∈ args, SetE O R a) → SetE O R (.op "\\X" args)
  | recordSet {O R} {fs : List (_root_.String × Expr)} : (∀ fe ∈ fs, SetE O R fe.2) → SetE O R (.recordSet fs)
end

/-- A module's definitions `Δ`, as ref has them (`mkWorld`: constants'
values, definitions and operators closed but for `Δ`), each standing for
what scope `Δ'` gives it; `OD` the operators'. `Δ'` gives the names ref
reserves what the prelude does, as `sem`'s scope does. -/
def DefsRep (M : Model U) (ι : _root_.String → U) (Δ : Env) (Δ' : Scope U) (OD : List _root_.String) : Prop :=
  (∀ o ∈ reserved, Δ.lookup o = none ∧ Δ'.lookup o = M.preludeScope.lookup o) ∧ (∀ x ∈ OD, x ∉ reserved) ∧
  ∀ x ∉ reserved, (Δ.lookup x = none ∧ Δ'.lookup x = none ∧ x ∉ OD) ∨
    (∃ v u, Δ.lookup x = some (.val v) ∧ Δ'.lookup x = some (.exp fun _ => u) ∧ Rep M ι v u) ∨
    (∃ d, Δ.lookup x = some (.expr d []) ∧ Δ'.lookup x = some (.exp (M.den Δ' d)) ∧ Core OD [] d) ∨
    (∃ ps d, Δ.lookup x = some (.op ps d []) ∧
      Δ'.lookup x = some (.op fun as => M.den (M.bindParams ps as ++ Δ') d) ∧ ps ≠ [] ∧
      (∀ p ∈ ps, p ∉ reserved) ∧ Core OD [] d ∧ x ∈ OD) ∨
    (∃ d, Δ.lookup x = some (.expr d []) ∧ Δ'.lookup x = some (.exp (M.den Δ' d)) ∧ SetE OD [] d ∧ x ∈ OD)

/-- A function ref keeps unevaluated, `L`, stands for `F` to depth `N`:
where ref applies it, below that depth, to a value written its one way,
it gives `F`'s value there. -/
def FcnRep (M : Model U) (ι : _root_.String → U) (w : World) (N : _root_.Nat) (L : Val) (F : U) : Prop :=
  ∀ k < N, ∀ a A r, Canon a → Rep M ι a A → (tie Oracle.exec w k).app L a = .ok r → Rep M ι r (M.fapply F A)

omit h in
theorem FcnRep.mono {w N N' L F} (hf : FcnRep M ι w N L F) (hN : N' ≤ N) : FcnRep M ι w N' L F :=
  fun k hk => hf k (by omega)

/-- Names bound as ref binds them, each to what it stands for: a value to
its element, an expression (a definition, `LET x == d`) to its meaning
where it is defined, an operator (`LET x(ps) == d`) to its body's meaning
of its arguments, a recursive function to the function, to depth `N`;
beneath them the module's definitions; `O` the names of the operators,
`R` of the recursive functions. -/
inductive EnvRep (M : Model U) (ι : _root_.String → U) (Δ : Env) (Δ' : Scope U) (w : World) (N : _root_.Nat) :
    List _root_.String → List _root_.String → Env → Scope U → Prop
  | nil {OD} : DefsRep M ι Δ Δ' OD → EnvRep M ι Δ Δ' w N OD [] [] Δ'
  | val {O R x v u ρ ρ'} : x ∉ reserved → x ∉ R → Rep M ι v u → EnvRep M ι Δ Δ' w N O R ρ ρ' →
      EnvRep M ι Δ Δ' w N O R ((x, .val v) :: ρ) ((x, .exp fun _ => u) :: ρ')
  | expr {O R O₀ R₀ x d ρ₀ ρ₀' ρ ρ'} : x ∉ reserved → x ∉ R → Core O₀ R₀ d → EnvRep M ι Δ Δ' w N O₀ R₀ ρ₀ ρ₀' →
      EnvRep M ι Δ Δ' w N O R ρ ρ' → EnvRep M ι Δ Δ' w N O R ((x, .expr d ρ₀) :: ρ) ((x, .exp (M.den ρ₀' d)) :: ρ')
  | op {O R O₀ R₀ x ps d ρ₀ ρ₀' ρ ρ'} : x ∉ reserved → ps ≠ [] → (∀ p ∈ ps, p ∉ reserved) → (∀ p ∈ ps, p ∉ R₀) →
      Core O₀ R₀ d → EnvRep M ι Δ Δ' w N O₀ R₀ ρ₀ ρ₀' → EnvRep M ι Δ Δ' w N O R ρ ρ' →
      EnvRep M ι Δ Δ' w N (x :: O) R ((x, .op ps d ρ₀) :: ρ)
        ((x, .op fun as => M.den (M.bindParams ps as ++ ρ₀') d) :: ρ')
  | setExpr {O R O₀ R₀ x d ρ₀ ρ₀' ρ ρ'} : x ∉ reserved → x ∉ R → SetE O₀ R₀ d → EnvRep M ι Δ Δ' w N O₀ R₀ ρ₀ ρ₀' →
      EnvRep M ι Δ Δ' w N O R ρ ρ' →
      EnvRep M ι Δ Δ' w N (x :: O) R ((x, .expr d ρ₀) :: ρ) ((x, .exp (M.den ρ₀' d)) :: ρ')
  | self {O R L F ρ ρ'} : EnvRep M ι Δ Δ' w N O R ρ ρ' →
      EnvRep M ι Δ Δ' w N O R (("$self", .val L) :: ρ) (("$self", .exp fun _ => F) :: ρ')
  | fcn {O R f L F ρ₀ ρ ρ'} : f ∉ reserved → ρ₀.lookup "$self" = some (.val L) → FcnRep M ι w N L F →
      EnvRep M ι Δ Δ' w N O R ρ ρ' →
      EnvRep M ι Δ Δ' w N (f :: O) (f :: R) ((f, .expr (.name "$self") ρ₀) :: ρ) ((f, .exp fun _ => F) :: ρ')

omit h in
theorem EnvRep.mono {w N N' O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι Δ Δ' w N O R ρ ρ') (hN : N' ≤ N) :
    EnvRep M ι Δ Δ' w N' O R ρ ρ' := by
  induction hr with
  | nil hD => exact .nil hD
  | val hx hR r _ ih => exact .val hx hR r ih
  | expr hx hR cd _ _ ih0 ih => exact .expr hx hR cd ih0 ih
  | op hx hps hp hpR cd _ _ ih0 ih => exact .op hx hps hp hpR cd ih0 ih
  | setExpr hx hR cd _ _ ih0 ih => exact .setExpr hx hR cd ih0 ih
  | self _ ih => exact .self ih
  | fcn hf hL hF _ ih => exact .fcn hf hL (hF.mono hN) ih

omit h in
theorem EnvRep.lookup {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι Δ Δ' w N O R ρ ρ') {x : _root_.String}
    (hx : x ∉ reserved) :
    ((ρ.lookup x <|> Δ.lookup x) = none ∧ ρ'.lookup x = none ∧ x ∉ O) ∨
    (∃ v u, (ρ.lookup x <|> Δ.lookup x) = some (.val v) ∧ ρ'.lookup x = some (.exp fun _ => u) ∧ Rep M ι v u ∧
      x ∉ R) ∨
    (∃ O₀ R₀ d ρ₀ ρ₀', (ρ.lookup x <|> Δ.lookup x) = some (.expr d ρ₀) ∧ ρ'.lookup x = some (.exp (M.den ρ₀' d)) ∧
      Core O₀ R₀ d ∧ EnvRep M ι Δ Δ' w N O₀ R₀ ρ₀ ρ₀' ∧ x ∉ R) ∨
    (∃ O₀ R₀ ps d ρ₀ ρ₀', (ρ.lookup x <|> Δ.lookup x) = some (.op ps d ρ₀) ∧
      ρ'.lookup x = some (.op fun as => M.den (M.bindParams ps as ++ ρ₀') d) ∧ ps ≠ [] ∧
      (∀ p ∈ ps, p ∉ reserved) ∧ (∀ p ∈ ps, p ∉ R₀) ∧ Core O₀ R₀ d ∧ EnvRep M ι Δ Δ' w N O₀ R₀ ρ₀ ρ₀' ∧ x ∈ O) ∨
    (∃ O₀ R₀ d ρ₀ ρ₀', (ρ.lookup x <|> Δ.lookup x) = some (.expr d ρ₀) ∧ ρ'.lookup x = some (.exp (M.den ρ₀' d)) ∧
      SetE O₀ R₀ d ∧ EnvRep M ι Δ Δ' w N O₀ R₀ ρ₀ ρ₀' ∧ x ∈ O ∧ x ∉ R) ∨
    (∃ L F ρ₀, (ρ.lookup x <|> Δ.lookup x) = some (.expr (.name "$self") ρ₀) ∧ ρ₀.lookup "$self" = some (.val L) ∧
      ρ'.lookup x = some (.exp fun _ => F) ∧ FcnRep M ι w N L F ∧ x ∈ O ∧ x ∈ R) := by
  induction hr with
  | @nil OD hD =>
    show (Δ.lookup x = none ∧ _) ∨ (∃ v u, Δ.lookup x = _ ∧ _) ∨ (∃ O₀ R₀ d ρ₀ ρ₀', Δ.lookup x = _ ∧ _) ∨
      (∃ O₀ R₀ ps d ρ₀ ρ₀', Δ.lookup x = _ ∧ _) ∨ (∃ O₀ R₀ d ρ₀ ρ₀', Δ.lookup x = _ ∧ _) ∨
      (∃ L F ρ₀, Δ.lookup x = _ ∧ _)
    rcases hD.2.2 x hx with h0 | ⟨v, u, h1, h2, r⟩ | ⟨d, h1, h2, cd⟩ | ⟨ps, d, h1, h2, h3, h4, h5, h6⟩ |
      ⟨d, h1, h2, cd, h3⟩
    · exact .inl h0
    · exact .inr (.inl ⟨v, u, h1, h2, r, List.not_mem_nil⟩)
    · exact .inr (.inr (.inl ⟨OD, [], d, [], Δ', h1, h2, cd, .nil hD, List.not_mem_nil⟩))
    · exact .inr (.inr (.inr (.inl ⟨OD, [], ps, d, [], Δ', h1, h2, h3, h4, fun _ _ => List.not_mem_nil, h5, .nil hD,
        h6⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨OD, [], d, [], Δ', h1, h2, cd, .nil hD, h3, List.not_mem_nil⟩))))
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
  | @op O R O₀ R₀ y ps d ρ₀ ρ₀' ρ ρ' _ hps hp hpR cd r0 _ _ ih =>
    simp only [List.lookup]
    by_cases e : x = y
    · subst e
      exact .inr (.inr (.inr (.inl ⟨O₀, R₀, ps, d, ρ₀, ρ₀', by simp, by simp, hps, hp, hpR, cd, r0, .head _⟩)))
    · have : (x == y) = false := by simp [e]
      simp only [this]
      rcases ih with ⟨h1, h2, h3⟩ | ih | ih | ⟨O₁, R₁, ps', d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6, h7, h8⟩ |
        ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨L, F, ρ₁, h1, h2, h3, h4, h5, h6⟩
      · exact .inl ⟨h1, h2, by simp [e, h3]⟩
      · exact .inr (.inl ih)
      · exact .inr (.inr (.inl ih))
      · exact .inr (.inr (.inr (.inl ⟨O₁, R₁, ps', d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6, h7, .tail _ h8⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, h6⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨L, F, ρ₁, h1, h2, h3, h4, .tail _ h5, h6⟩))))
  | @setExpr O R O₀ R₀ y d ρ₀ ρ₀' ρ ρ' _ hR cd r0 _ _ ih =>
    simp only [List.lookup]
    by_cases e : x = y
    · subst e; exact .inr (.inr (.inr (.inr (.inl ⟨O₀, R₀, d, ρ₀, ρ₀', by simp, by simp, cd, r0, .head _, hR⟩))))
    · have : (x == y) = false := by simp [e]
      simp only [this]
      rcases ih with ⟨h1, h2, h3⟩ | ih | ih | ⟨O₁, R₁, ps', d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6, h7, h8⟩ |
        ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨L, F, ρ₁, h1, h2, h3, h4, h5, h6⟩
      · exact .inl ⟨h1, h2, by simp [e, h3]⟩
      · exact .inr (.inl ih)
      · exact .inr (.inr (.inl ih))
      · exact .inr (.inr (.inr (.inl ⟨O₁, R₁, ps', d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6, h7, .tail _ h8⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, h6⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨L, F, ρ₁, h1, h2, h3, h4, .tail _ h5, h6⟩))))
  | self _ ih =>
    have : (x == "$self") = false := by simp; rintro rfl; exact hx (by simp [reserved])
    simp only [List.lookup, this]; exact ih
  | @fcn O R f L F ρ₀ ρ ρ' _ hL hF _ ih =>
    simp only [List.lookup]
    by_cases e : x = f
    · subst e; exact .inr (.inr (.inr (.inr (.inr ⟨L, F, ρ₀, by simp, hL, by simp, hF, .head _, .head _⟩))))
    · have : (x == f) = false := by simp [e]
      simp only [this]
      rcases ih with ⟨h1, h2, h3⟩ | ⟨v, u, h1, h2, h3, h4⟩ | ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5⟩ |
        ⟨O₁, R₁, ps', d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6, h7, h8⟩ |
        ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6⟩ | ⟨L', F', ρ₁, h1, h2, h3, h4, h5, h6⟩
      · exact .inl ⟨h1, h2, by simp [e, h3]⟩
      · exact .inr (.inl ⟨v, u, h1, h2, h3, by simp [e, h4]⟩)
      · exact .inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, by simp [e, h5]⟩))
      · exact .inr (.inr (.inr (.inl ⟨O₁, R₁, ps', d', ρ₁, ρ₁', h1, h2, h3, h4, h5, h6, h7, .tail _ h8⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨O₁, R₁, d', ρ₁, ρ₁', h1, h2, h3, h4, .tail _ h5, by simp [e, h6]⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨L', F', ρ₁, h1, h2, h3, h4, .tail _ h5, .tail _ h6⟩))))

omit h in
theorem EnvRep.lookup_prelude {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι Δ Δ' w N O R ρ ρ')
    {o : _root_.String} (ho : o ∈ reserved) (hs : o ≠ "$self") :
    (ρ.lookup o <|> Δ.lookup o) = none ∧ ρ'.lookup o = M.preludeScope.lookup o := by
  induction hr with
  | nil hD => exact hD.1 o ho
  | @val _ _ y v u ρ ρ' hy _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih
  | @expr _ _ _ _ y d ρ₀ ρ₀' ρ ρ' hy _ _ _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih
  | @op _ _ _ _ y _ _ _ _ _ _ hy _ _ _ _ _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih
  | @setExpr _ _ _ _ y _ _ _ _ _ hy _ _ _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih
  | self _ ih =>
    have : (o == "$self") = false := by simpa using hs
    simp only [List.lookup, this]; exact ih
  | @fcn _ _ y _ _ _ _ _ hy _ _ _ ih =>
    have : (o == y) = false := by simp; rintro rfl; exact hy ho
    simp only [List.lookup, this]; exact ih

omit h in
theorem EnvRep.lookup_op {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι Δ Δ' w N O R ρ ρ') {o : _root_.String}
    (ho : o ∈ reserved) (hp : o ∉ prelude.map (·.1)) (hs : o ≠ "$self") :
    (ρ.lookup o <|> Δ.lookup o) = none ∧ ρ'.lookup o = none := by
  rw [← preludeScope_none hp]; exact hr.lookup_prelude ho hs

omit h in
theorem core_ne_self {o : _root_.String} (ho : o ∈ coreOps) : o ≠ "$self" := by
  rintro rfl; revert ho; decide

omit h in
theorem EnvRep.lookup_core {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι Δ Δ' w N O R ρ ρ') {o : _root_.String}
    (ho : o ∈ coreOps) : (ρ.lookup o <|> Δ.lookup o) = none ∧ ρ'.lookup o = none :=
  hr.lookup_op (reserved_of_core ho) (core_not_prelude o ho) (core_ne_self ho)

omit h in
theorem EnvRep.ops {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι Δ Δ' w N O R ρ ρ') : ∀ x ∈ O, x ∉ reserved := by
  induction hr with
  | nil hD => exact hD.2.1
  | val _ _ _ _ ih => exact ih
  | expr _ _ _ _ _ _ ih => exact ih
  | op hx _ _ _ _ _ _ _ ih =>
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
  | fcn hx _ _ _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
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
/-- Parameters bound to expressions, where the call is. -/
theorem EnvRep.zip {w N} {O R O₀ R₀ : List _root_.String} {ρ ρ₀ : Env} {ρ' ρ₀' : Scope U}
    (hr : EnvRep M ι Δ Δ' w N O R ρ ρ') (r0 : EnvRep M ι Δ Δ' w N O₀ R₀ ρ₀ ρ₀') :
    ∀ (ps : List _root_.String) (args : List Expr), (∀ p ∈ ps, p ∉ reserved) → (∀ p ∈ ps, p ∉ R₀) →
    (∀ a ∈ args, Core O R a) → EnvRep M ι Δ Δ' w N O₀ R₀ (ps.zip (args.map fun a => Def.expr a ρ) ++ ρ₀)
      (ps.zip (args.map fun a => Meaning.exp (M.den ρ' a)) ++ ρ₀')
  | [], _, _, _, _ => r0
  | _ :: _, [], _, _, _ => r0
  | p :: ps, a :: args, hp, hpR, ca =>
    .expr (hp p (.head _)) (hpR p (.head _)) (ca a (.head _)) hr
      (EnvRep.zip hr r0 ps args (fun q hq => hp q (.tail _ hq)) (fun q hq => hpR q (.tail _ hq))
        (fun b hb => ca b (.tail _ hb)))

omit h in
/-- An argument that is no operator's name ref passes as an expression. -/
theorem arg_expr {O' w n N O R} {ρ : Env} {ρ' : Scope U} (hw : w.defs = Δ) (hr : EnvRep M ι Δ Δ' w N O R ρ ρ')
    {a : Expr} (ca : Core O R a) : (tie O' w n).arg ρ a = .expr a ρ := by
  cases ca with
  | @name _ _ g hgr _ hg =>
    rcases hr.lookup hgr with ⟨h1, -⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
      ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, hx⟩ | ⟨_, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, _, -, -, -, -, hx, -⟩
    · simp [Ctx.arg, tie_w, hw, h1]
    · simp [Ctx.arg, tie_w, hw, h1]
    · simp [Ctx.arg, tie_w, hw, h1]
    · exact absurd hx hg
    · exact absurd hx hg
    · exact absurd hx hg
  | _ => simp [Ctx.arg]

omit h in
theorem denArgs_exp {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι Δ Δ' w N O R ρ ρ') :
    ∀ {args : List Expr}, (∀ a ∈ args, Core O R a) → M.denArgs ρ' args = args.map fun a => .exp (M.den ρ' a)
  | [], _ => by rw [denArgs]; rfl
  | a :: args, ca => by
    have ih := denArgs_exp hr (fun b hb => ca b (.tail _ hb))
    cases ca a (.head _) with
    | @name _ _ g hgr _ hg =>
      rcases hr.lookup hgr with ⟨-, h2, -⟩ | ⟨_, _, -, h2, -⟩ | ⟨_, _, _, _, _, -, h2, -⟩ |
        ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, hx⟩ | ⟨_, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, _, -, -, -, -, hx, -⟩
      · simp [denArgs, h2, ih]
      · simp [denArgs, h2, ih]
      · simp [denArgs, h2, ih]
      · exact absurd hx hg
      · exact absurd hx hg
      · exact absurd hx hg
    | _ => simp [denArgs, ih]

omit h in
theorem bindParams_exp (ps : List _root_.String) (es : List (Exp U)) :
    M.bindParams ps (es.map .exp) = ps.zip (es.map .exp) := by
  simp only [bindParams, List.map_map]; rfl

omit h in
theorem den_op {ρ' : Scope U} {o : _root_.String} {args : List Expr}
    (ho : o ∉ ["'", "UNCHANGED", "[A]_", "<<A>>_", "ENABLED"])
    (l2 : ρ'.lookup o = none) (m : Moment U) : M.den ρ' (.op o args) m = M.op o (args.map (M.den ρ' · m)) := by
  rw [den, l2]; simp only
  rw [prim_op ho _, denList_eq]
  simp only [List.map_map]; rfl

omit h in
theorem den_coreOp {ρ' : Scope U} {o : _root_.String} {args : List Expr} (ho : o ∈ coreOps)
    (l2 : ρ'.lookup o = none) (m : Moment U) : M.den ρ' (.op o args) m = M.op o (args.map (M.den ρ' · m)) :=
  den_op (fun hm => by
      simp only [coreOps, List.mem_cons, List.not_mem_nil, or_false] at ho hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp at ho) l2 m

omit h in
theorem den_setOp {ρ' : Scope U} {o : _root_.String} {args : List Expr} (ho : o ∈ setOps)
    (l2 : ρ'.lookup o = none) (m : Moment U) : M.den ρ' (.op o args) m = M.op o (args.map (M.den ρ' · m)) :=
  den_op (fun hm => by
      simp only [setOps, List.mem_cons, List.not_mem_nil, or_false] at ho hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp at ho) l2 m

omit h in
theorem setOp_reserved : ∀ o ∈ setOps, o ∈ reserved ∧ o ∉ prelude.map (·.1) := by decide

omit h in
theorem setOp_ne_self {o : _root_.String} (ho : o ∈ setOps) : o ≠ "$self" := by
  rintro rfl; revert ho; decide

omit h in
theorem pre_ne_self {o : _root_.String} {k : _root_.Nat} (ho : (o, k) ∈ preOps) : o ≠ "$self" := by
  rintro rfl; simp [preOps] at ho

omit h in
theorem den_pre {w N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι Δ Δ' w N O R ρ ρ') {o : _root_.String}
    {args : List Expr} (ho : (o, args.length) ∈ preOps) (hargs : ∀ a ∈ args, Core O R a) (m : Moment U) :
    M.den ρ' (.op o args) m = M.preludeOp o (args.map (M.den ρ' · m)) := by
  obtain ⟨ps, ρ₀, d, hl, hd⟩ := preludeScope_pre (M := M) ho
  obtain ⟨-, l2⟩ := hr.lookup_prelude (pre_reserved _ ho) (pre_ne_self ho)
  rw [den, l2, hl]; simp only
  rw [denArgs_exp hr hargs, show args.map (fun a => Arg.exp (M.den ρ' a)) = (args.map (M.den ρ')).map .exp by
    simp [List.map_map], hd _ m (by simp)]
  simp [List.map_map]; rfl

omit h in
theorem Core.not_any {O R} {e : Expr} : Core O R e → (e matches .name "$any") = false := fun c => by
  cases c with
  | @name _ _ x _ hx _ =>
    by_cases e : x = "$any"
    · subst e; exact absurd (of_decide_eq_true rfl) hx
    · simp [e]
  | _ => rfl

omit h in
theorem SetE.not_any {O R} {e : Expr} : SetE O R e → (e matches .name "$any") = false := fun c => by
  cases c with
  | core c => exact c.not_any
  | @name _ _ x _ hx _ =>
    by_cases e : x = "$any"
    · subst e; exact absurd (of_decide_eq_true rfl) hx
    · simp [e]
  | _ => rfl

section
omit h
variable {w : World} (hw : w.defs = Δ)
include hw

theorem const_set_args {k n : _root_.Nat} {N O R ρ ρ' o args} (hr : EnvRep M ι Δ Δ' w N O R ρ ρ') {m₁ m₂ : Moment U}
    (ho : o ∈ setOps) (hk : (tie Oracle.exec w k).constLevel (n + 1) ρ (.op o args) = true)
    (ha : ∀ a ∈ args, (tie Oracle.exec w k).constLevel n ρ a = true → M.den ρ' a m₁ = M.den ρ' a m₂) :
    M.den ρ' (.op o args) m₁ = M.den ρ' (.op o args) m₂ := by
  have ⟨l1, l2⟩ := hr.lookup_op (setOp_reserved o ho).1 (setOp_reserved o ho).2 (setOp_ne_self ho)
  have hst : Ctx.strictOps.contains o = true := by
    simp only [setOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> decide
  simp only [Ctx.constLevel, lookup_eq, hw, l1, hst, Bool.or_true, Bool.true_and, List.all_eq_true] at hk
  rw [den_setOp ho l2, den_setOp ho l2]
  congr 1
  exact List.map_congr_left fun a ha' => ha a ha' (hk a ha')

mutual
/-- An expression ref finds of constant level means the same at moments
that agree on every name but the variables. -/
theorem const_den {k : _root_.Nat} (n : _root_.Nat) {N O R ρ ρ' e} (hr : EnvRep M ι Δ Δ' w N O R ρ ρ') (ce : Core O R e)
    (hk : (tie Oracle.exec w k).constLevel n ρ e = true) (m₁ m₂ : Moment U)
    (hm : ∀ x, x ∉ w.vars → m₁.cur x = m₂.cur x) : M.den ρ' e m₁ = M.den ρ' e m₂ := by
  match n, hk with
  | 0, hk => simp [Ctx.constLevel] at hk
  | n + 1, hk =>
    cases ce with
    | bool => rfl
    | int => rfl
    | str => rfl
    | @name _ _ x hxr hx hxO =>
      rcases hr.lookup hxr with ⟨h1, h2, -⟩ | ⟨v, u, h1, h2, -⟩ | ⟨O₀, R₀, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ |
        ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, hx'⟩ | ⟨_, _, _, _, _, -, -, -, -, hx', -⟩ | ⟨_, _, _, -, -, -, -, hx', -⟩
      · simp only [Ctx.constLevel, lookup_eq, hw, h1] at hk
        rw [den, h2]; simp only
        unfold free; split <;> first | rfl | exact hm x (by simpa using hk)
      · rw [den, h2]
      · simp only [Ctx.constLevel, lookup_eq, hw, h1] at hk
        rw [den, h2]; exact const_den n r0 cd hk m₁ m₂ hm
      · exact absurd hx' hxO
      · exact absurd hx' hxO
      · exact absurd hx' hxO
    | @op _ _ o args ho hargs =>
      have ⟨l1, l2⟩ := hr.lookup_core ho
      simp only [Ctx.constLevel, lookup_eq, hw, l1, Bool.and_eq_true, List.all_eq_true] at hk
      rw [den_coreOp ho l2, den_coreOp ho l2]
      congr 1
      exact List.map_congr_left fun a ha => const_den n hr (hargs a ha) (hk.2 a ha) m₁ m₂ hm
    | @call _ _ o args ho hargs =>
      rcases hr.lookup (hr.ops o ho) with ⟨-, -, hn⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
        ⟨O₀, R₀, ps, d, ρ₀, ρ₀', h1, h2, hps, hp, hpR, cd, r0, -⟩ | ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩
      rotate_left 4
      · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
      · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
      · exact absurd ho hn
      · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
      · simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
      · simp only [Ctx.constLevel, lookup_eq, hw, h1, Bool.and_eq_true] at hk
        have harg : args.map ((tie Oracle.exec w k).arg ρ) = args.map fun a => Def.expr a ρ :=
          List.map_congr_left fun a ha => arg_expr hw hr (hargs a ha)
        rw [harg] at hk
        rw [den, h2]; simp only
        rw [denArgs_exp hr hargs, show (args.map fun a => Arg.exp (M.den ρ' a)) = (args.map (M.den ρ')).map .exp by
          simp [List.map_map], bindParams_exp, List.map_map]
        exact const_den n (hr.zip r0 ps args hp hpR hargs) cd hk.2 m₁ m₂ hm
    | prime =>
      obtain ⟨l1, -⟩ := hr.lookup_op (show "'" ∈ reserved by simp [reserved]) (by decide) (by decide)
      simp [Ctx.constLevel, lookup_eq, hw, l1, Ctx.strictOps] at hk
    | unchanged =>
      obtain ⟨l1, -⟩ := hr.lookup_op (show "UNCHANGED" ∈ reserved by simp [reserved]) (by decide) (by decide)
      simp [Ctx.constLevel, lookup_eq, hw, l1, Ctx.strictOps] at hk
    | @memSet _ _ o a S ho' ca cs =>
      have ho : o ∈ coreOps := by rcases ho' with rfl | rfl | rfl <;> simp [coreOps]
      have ⟨l1, l2⟩ := hr.lookup_core ho
      simp only [Ctx.constLevel, lookup_eq, hw, l1, Bool.and_eq_true, List.all_eq_true] at hk
      rw [den_coreOp ho l2, den_coreOp ho l2]
      simp only [List.map_cons, List.map_nil]
      rw [const_den n hr ca (hk.2 a (by simp)) m₁ m₂ hm, const_den_set n hr cs (hk.2 S (by simp)) m₁ m₂ hm]
    | @pre _ _ o args ho hargs =>
      obtain ⟨l1, -⟩ := hr.lookup_prelude (pre_reserved _ ho) (pre_ne_self ho)
      rw [den_pre hr ho hargs, den_pre hr ho hargs]
      have hst : Ctx.strictOps.contains o = true := by
        simp only [preOps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ho
        rcases ho with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
      simp only [Ctx.constLevel, lookup_eq, hw, l1, hst, Bool.and_eq_true, List.all_eq_true] at hk
      congr 1
      exact List.map_congr_left fun a ha => const_den n hr (hargs a ha) (hk.2 a ha) m₁ m₂ hm
    | _ => simp [Ctx.constLevel] at hk
termination_by (n, 0)

/-- So does a set expression. -/
theorem const_den_set {k : _root_.Nat} (n : _root_.Nat) {N O R ρ ρ' S} (hr : EnvRep M ι Δ Δ' w N O R ρ ρ')
    (cs : SetE O R S) (hk : (tie Oracle.exec w k).constLevel n ρ S = true) (m₁ m₂ : Moment U)
    (hm : ∀ x, x ∉ w.vars → m₁.cur x = m₂.cur x) : M.den ρ' S m₁ = M.den ρ' S m₂ := by
  match n, hk, cs with
  | n, hk, .core ce => exact const_den n hr ce hk m₁ m₂ hm
  | 0, hk, _ => simp [Ctx.constLevel] at hk
  | n + 1, hk, .name hxr hx' hxR =>
    rcases hr.lookup hxr with ⟨h1, h2, -⟩ | ⟨v, u, h1, h2, -⟩ | ⟨O₀, R₀, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ |
      ⟨_, _, ps, _, _, _, h1, -, hps, -⟩ | ⟨O₀, R₀, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ | ⟨_, _, _, -, -, -, -, -, hR⟩
    · simp only [Ctx.constLevel, lookup_eq, hw, h1] at hk
      rw [den, h2]; simp only
      unfold free; split <;> first | rfl | exact hm _ (by simpa using hk)
    · rw [den, h2]
    · simp only [Ctx.constLevel, lookup_eq, hw, h1] at hk
      rw [den, h2]; exact const_den n r0 cd hk m₁ m₂ hm
    · cases ps with
      | nil => exact absurd rfl hps
      | cons => simp [Ctx.constLevel, lookup_eq, hw, h1] at hk
    · simp only [Ctx.constLevel, lookup_eq, hw, h1] at hk
      rw [den, h2]; exact const_den_set n r0 cd hk m₁ m₂ hm
    · exact absurd hR hxR
  | n + 1, _, .nat =>
    rw [den, (hr.lookup_op (show "Nat" ∈ reserved by simp [reserved]) (by decide) (by decide)).2]; rfl
  | n + 1, _, .int =>
    rw [den, (hr.lookup_op (show "Int" ∈ reserved by simp [reserved]) (by decide) (by decide)).2]; rfl
  | n + 1, hk, .recordSet _ => simp [Ctx.constLevel] at hk
  | n + 1, hk, @SetE.subset _ _ _ ca =>
    refine const_set_args hw hr (show "SUBSET" ∈ setOps by decide) hk fun b hb hb' => ?_
    simp only [List.mem_singleton] at hb; subst hb; exact const_den_set n hr ca hb' m₁ m₂ hm
  | n + 1, hk, @SetE.seq _ _ _ ca =>
    refine const_set_args hw hr (show "Seq" ∈ setOps by decide) hk fun b hb hb' => ?_
    simp only [List.mem_singleton] at hb; subst hb; exact const_den_set n hr ca hb' m₁ m₂ hm
  | n + 1, hk, @SetE.funSet _ _ _ _ ca cb =>
    refine const_set_args hw hr (show "->" ∈ setOps by decide) hk fun d hd hd' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact const_den n hr ca hd' m₁ m₂ hm
    · exact const_den_set n hr cb hd' m₁ m₂ hm
  | n + 1, hk, @SetE.product _ _ _ cargs =>
    exact const_set_args hw hr (show "\\X" ∈ setOps by decide) hk fun d hd hd' =>
      const_den_set n hr (cargs d hd) hd' m₁ m₂ hm
termination_by (n, 1)
end

end

section
variable {w : World} (hι : ∀ x y, ι x = ι y → x = y) (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int"], x ∉ w.vars)
include hι hw hv


omit hw hv in
theorem pre_rep {n : _root_.Nat} {o : _root_.String} {vs : List Val} {v : Val} (ho : (o, vs.length) ∈ preOps)
    (hvs : ∀ v ∈ vs, Ground v ∧ M.Wf ι v) (e : (tie Oracle.exec w n).strict o vs = .ok v) :
    Rep M ι v (M.preludeOp o (vs.map (M.ofVal ι))) := by
  have rep : ∀ v ∈ vs, Rep M ι v (M.ofVal ι v) := fun v hv => ⟨(hvs v hv).1, (hvs v hv).2, rfl⟩
  simp only [preOps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ho
  rcases ho with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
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

omit hι hw hv in
theorem rep_canon {v : Val} {u : U} (r : Rep M ι v u) : Rep M ι v.canon u := by
  have ⟨w', e'⟩ := canon_sound h r.1 r.2.1
  exact ⟨ground_of_canon _ (canon_canon _) (ground_canon _ (ground_of_Ground r.1)), w', by rw [e', r.2.2]⟩

omit hw hv in
/-- A binder over a set with nothing kept unevaluated, of its body's values. -/
theorem binder_rep {n N : _root_.Nat}
    (ih : ∀ {O R} σ m, StRep M ι w.vars σ m → ∀ ρ ρ' e v, EnvRep M ι Δ Δ' w N O R ρ ρ' → Core O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι w.vars σ m) {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι Δ Δ' w N O R ρ ρ')
    {b : Binder} {x : _root_.String} {s body : Expr} {S₀ v : Val} (hr1 : b ≠ .recfcn) (hr2 : b ≠ .select)
    (hx : x ∉ reserved) (hxR : x ∉ R) (hany : (s matches .name "$any") = false) (cb : Core O R body)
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
      exact rep_of_holds isBool_All ((all_holds h hB hl (boolean_ok er)))
    · obtain ⟨r, er, rfl⟩ := bool_map_ok ev
      split
      · exfalso; simp_all
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eS, ofVal_set]
      exact rep_of_holds isBool_Ex ((ex_holds h hB hl (boolean_ok er)))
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


theorem eval_rep {n N : _root_.Nat}
    (ih : ∀ {O R} σ m, StRep M ι w.vars σ m → ∀ ρ ρ' e v, EnvRep M ι Δ Δ' w N O R ρ ρ' → Core O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (ihS : ∀ {O R} σ m, StRep M ι w.vars σ m → ∀ ρ ρ' e v, EnvRep M ι Δ Δ' w N O R ρ ρ' → SetE O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → SetRep M ι w v (M.den ρ' e m))
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι w.vars σ m) {ρ : Env} {ρ' : Scope U} {e : Expr} {v : Val} (hr : EnvRep M ι Δ Δ' w N O R ρ ρ') (ce : Core O R e)
    (ev : (tie Oracle.exec w n).eval σ ρ e = .ok v) : Rep M ι v (M.den ρ' e m) := by
  cases ce with
  | bool b => unfold Ctx.eval at ev; cases ev; rw [den]; exact rep_bool b
  | int k => unfold Ctx.eval at ev; cases ev; rw [den]; exact rep_int k
  | str s' => unfold Ctx.eval at ev; cases ev; rw [den]; exact ⟨.str _, by rw [Wf] <;> simp, by simp⟩
  | @name _ _ x hxr hx hxO =>
    simp only [Ctx.eval] at ev
    rw [lookup_eq, hw] at ev
    rcases hr.lookup hxr with ⟨h1, h2, -⟩ | ⟨v', u, h1, h2, r, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ |
      ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, hx'⟩ | ⟨_, _, _, _, _, -, -, -, -, hx', -⟩ | ⟨_, _, _, -, -, -, -, hx', -⟩
    rotate_left 4
    · exact absurd hx' hxO
    · exact absurd hx' hxO
    · rw [h1] at ev
      simp only [tie_w] at ev
      split at ev
      · rename_i hvx
        have hb : x ≠ "BOOLEAN" := fun e => hv _ (by simp) (e ▸ List.contains_iff_mem.1 hvx)
        have hf : M.free x m = m.cur x := by
          unfold free; split <;> simp_all
        rw [den, h2]; simp only; rw [hf]
        obtain ⟨cur, nxt, p⟩ := σ
        obtain ⟨-, hcur, -, -⟩ := hs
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
      have hm : ∀ e' ∈ ((arms.zip gs).filter (·.2)).map (·.1.2), Core O R e' := fun e' he' => by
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
  | @letOp _ _ x ps d body hx hps hp hpR cd cb =>
    have hne : ps.isEmpty = false := by cases ps; exact absurd rfl hps; rfl
    simp only [Ctx.eval, hne, Bool.false_eq_true, ↓reduceIte] at ev
    rw [den]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih σ m hs _ _ body v (.op hx hps hp hpR cd hr hr) cb ev
  | @call _ _ o args ho hargs =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    simp only [Ctx.eval] at ev
    rcases hr.lookup (hr.ops o ho) with ⟨-, -, hn⟩ | ⟨v', u, h1, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, -⟩ |
      ⟨O₀, R₀, ps, d, ρ₀, ρ₀', h1, h2, hps, hp, hpR, cd, r0, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, -⟩ | ⟨_, _, ρ₀, h1, -⟩
    rotate_left 4
    · have hl : c.lookup ρ o = some (.expr d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · have hl : c.lookup ρ o = some (.expr (.name "$self") ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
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
      have harg : args.map (c.arg ρ) = args.map fun a => Def.expr a ρ :=
        List.map_congr_left fun a ha => hc ▸ arg_expr hw hr (hargs a ha)
      rw [harg] at ev
      rw [den, h2]
      simp only
      rw [denArgs_exp hr hargs, show (args.map fun a => Arg.exp (M.den ρ' a)) = (args.map (M.den ρ')).map .exp by
        simp [List.map_map], bindParams_exp, List.map_map]
      exact ih σ m hs _ _ d v (hr.zip r0 ps args hp hpR hargs) cd ev
  | @prime _ _ e ce =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    have l := hr.lookup_op (show "'" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : c.lookup ρ "'" = none := by rw [← hc, lookup_eq, hw, l.1]
    simp only [Ctx.eval] at ev
    rw [op_prime c hl] at ev
    obtain ⟨cur, nxt, p⟩ := σ
    obtain ⟨hp, -, hnxt, -⟩ := hs
    cases p
    · simp only [St.primed, St.cur, St.nxt, Bool.false_eq_true, ↓reduceIte] at ev
      rw [den, l.2]
      show Rep M ι v (M.prime (M.den ρ' e) m)
      unfold prime; rw [← hp]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ih (.mk cur nxt true) { m with cur := m.nxt, primed := true } ⟨rfl, fun x v' hx => ?_, hnxt,
        fun _ _ => rfl⟩
        ρ ρ' e v hr ce ev
      simp only [↓reduceIte, Option.bind_eq_some_iff] at hx
      obtain ⟨t, ht, hx⟩ := hx
      exact hnxt t ht x v' hx
    · simp [St.primed, undef, throw, throwThe, MonadExceptOf.throw] at ev
  | @unchanged _ _ e ce =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "UNCHANGED" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : c.lookup ρ "UNCHANGED" = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [op_unchanged c hl] at ev
    obtain ⟨b, eb, rfl⟩ := bool_map_ok ev
    rw [den, l2]
    show Rep M ι _ (M.eq (M.prime (M.den ρ' e) m) (M.den ρ' e m))
    obtain ⟨cur, nxt, p⟩ := σ
    have hs' := hs
    obtain ⟨hp, -, hnxt, hrig⟩ := hs'
    unfold Ctx.unchanged at eb
    cases p
    · simp only [St.primed, St.cur, St.nxt, Bool.false_eq_true, ↓reduceIte] at eb
      unfold prime; rw [← hp]; simp only [Bool.false_eq_true, ↓reduceIte]
      split at eb
      · rename_i hk
        cases eb
        rw [const_den hw 100 hr ce (hc ▸ hk) _ m (fun x hx => hrig x hx)]
        exact rep_of_holds isBool_eq (by simp [holds_eq])
      · obtain ⟨v1, e1, eb⟩ := bind_ok eb
        obtain ⟨v2, e2, eb⟩ := bind_ok eb
        have r1 := ih (.mk cur nxt true) { m with cur := m.nxt, primed := true }
          ⟨rfl, fun x v' hx => by
            simp only [↓reduceIte, Option.bind_eq_some_iff] at hx
            obtain ⟨t, ht, hx⟩ := hx
            exact hnxt t ht x v' hx, hnxt, fun _ _ => rfl⟩ ρ ρ' e v1 hr ce e1
        have r2 := ih _ m hs ρ ρ' e v2 hr ce e2
        subst hc
        exact eq_rep h hι r1 r2 eb
    · simp [St.primed, undef, throw, throwThe, MonadExceptOf.throw] at eb
  | @memSet _ _ o a S ho' ca cs =>
    have ho : o ∈ coreOps := by rcases ho' with rfl | rfl | rfl <;> simp [coreOps]
    have ⟨l1, l2⟩ := hr.lookup_core ho
    generalize hc : tie Oracle.exec w n = c at ih ihS ev
    have hl : c.lookup ρ o = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp ho l2]
    simp only [List.map_cons, List.map_nil]
    rcases op_shape c (σ := σ) (args := [a, S]) hl ho with e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · rcases ho' with rfl | rfl | rfl <;> exact absurd h' (by decide)
    · rcases ho' with rfl | rfl | rfl <;> rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases ho' with rfl | rfl | rfl <;> rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_vals (by rcases ho' with rfl | rfl | rfl <;> decide) ev fun b hb vb eb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact force_ground c (ih σ m hs ρ ρ' b vb hr ca eb).1
      · exact (ihS σ m hs ρ ρ' b vb hr cs eb).force c
    obtain ⟨va, vS, ea, eS, rfl⟩ := mapM_two e2
    obtain ⟨ga, wa, ea'⟩ := ih σ m hs ρ ρ' a va hr ca ea
    have mS := (ihS σ m hs ρ ρ' S vS hr cs eS).memRep h hι
    subst hc
    rcases ho' with rfl | rfl | rfl
    · rw [strict_in] at e3
      obtain ⟨b, eb, rfl⟩ := bool_map_ok e3
      refine rep_of_holds (isBool_mem h) ?_
      show M.holds (M.mem _ _) ↔ _
      rw [ea']; exact (mS n va b ga wa eb).symm
    · rw [strict_notin] at e3
      rcases eb : (tie Oracle.exec w n).mem va vS with _ | b
      · rw [eb] at e3; cases e3
      rw [eb] at e3; cases e3
      refine rep_of_holds isBool_not ?_
      show M.holds (M.not (M.mem _ _)) ↔ _
      rw [holds_not, ea', ← mS n va b ga wa eb]; cases b <;> simp
    · exact subseteq_memRep h ⟨ga, wa, ea'⟩ mS e3
  | @pre _ _ o args ho hargs =>
    obtain ⟨l1, -⟩ := hr.lookup_prelude (pre_reserved _ ho) (pre_ne_self ho)
    generalize hc : tie Oracle.exec w n = c at ih ev
    have hl : c.lookup ρ o = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    have hop : c.op σ ρ o args = Ctx.op.strictOp c σ ρ o args := by
      have ho' := ho
      simp only [preOps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ho'
      rcases ho' with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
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
    rw [den_pre hr ho hargs, hm]
    exact pre_rep h hι (hlen ▸ ho) hg (hc ▸ e4)

omit h hι hv in
/-- The set operators', of what ref gives their arguments. -/
theorem eval_setOp {n N O R σ ρ ρ' o args v} (hr : EnvRep M ι Δ Δ' w N O R ρ ρ') (ho : o ∈ setOps)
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
    rcases ho with rfl | rfl | rfl | rfl <;> decide
  exact ⟨l2, strictOp_vals hne ev hf⟩

/-- A set expression's value, enumerated or not, stands for the set. -/
theorem eval_set_rep {n N : _root_.Nat}
    (ih : ∀ {O R} σ m, StRep M ι w.vars σ m → ∀ ρ ρ' e v, EnvRep M ι Δ Δ' w N O R ρ ρ' → Core O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (ihS : ∀ {O R} σ m, StRep M ι w.vars σ m → ∀ ρ ρ' e v, EnvRep M ι Δ Δ' w N O R ρ ρ' → SetE O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → SetRep M ι w v (M.den ρ' e m))
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι w.vars σ m) {ρ : Env} {ρ' : Scope U} {S : Expr} {v : Val}
    (hr : EnvRep M ι Δ Δ' w N O R ρ ρ') (cs : SetE O R S)
    (ev : (tie Oracle.exec w n).eval σ ρ S = .ok v) : SetRep M ι w v (M.den ρ' S m) := by
  have fS : ∀ a, SetE O R a → ∀ va, (tie Oracle.exec w n).ev σ ρ a = .ok va → (tie Oracle.exec w n).force va = pure va :=
    fun a ca va ea => (ihS σ m hs ρ ρ' a va hr ca ea).force _
  cases cs with
  | core ce => exact .inl (eval_rep h hι hw hv ih ihS hs hr ce ev)
  | @name _ _ x hxr hx hxR =>
    rcases hr.lookup hxr with ⟨-, -, hxO⟩ | ⟨v', u, h1, h2, r, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ |
      ⟨_, _, ps, d, ρ₀, _, h1, -, hps, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ | ⟨_, _, _, -, -, -, -, -, hR⟩
    · exact .inl (eval_rep h hι hw hv ih ihS hs hr (.name hxr hx hxO) ev)
    · simp only [Ctx.eval, lookup_eq, hw, h1] at ev; cases ev
      rw [den, h2]; exact .inl r
    · simp only [Ctx.eval, lookup_eq, hw, h1] at ev
      rw [den, h2]; exact .inl (ih σ m hs ρ₀ ρ₀' d v r0 cd ev)
    · cases ps with
      | nil => exact absurd rfl hps
      | cons => simp [Ctx.eval, lookup_eq, hw, h1, undef, throw, throwThe, MonadExceptOf.throw] at ev
    · simp only [Ctx.eval, lookup_eq, hw, h1] at ev
      rw [den, h2]; exact ihS σ m hs ρ₀ ρ₀' d v r0 cd ev
    · exact absurd hR hxR
  | nat =>
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "Nat" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "Nat" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval, hl, tie_w, show w.vars.contains "Nat" = false by simpa using hv "Nat" (by simp),
      Bool.false_eq_true, ↓reduceIte, Ctx.constant] at ev
    cases ev
    rw [den, l2]; exact setRep_lazy rfl (memRep_nat h)
  | int =>
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "Int" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "Int" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval, hl, tie_w, show w.vars.contains "Int" = false by simpa using hv "Int" (by simp),
      Bool.false_eq_true, ↓reduceIte, Ctx.constant] at ev
    cases ev
    rw [den, l2]; exact setRep_lazy rfl (memRep_int h)
  | @subset _ _ a ca =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (by decide) ev fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact fS _ ca
    obtain ⟨va, ea, rfl⟩ := mapM_one e2
    rw [den_setOp (by decide) l2]
    exact subset_setRep h hι (ihS σ m hs ρ ρ' a va hr ca ea) e3
  | @seq _ _ a ca =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (by decide) ev fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact fS _ ca
    obtain ⟨va, ea, rfl⟩ := mapM_one e2
    rw [den_setOp (by decide) l2]
    exact seq_setRep h hι (ihS σ m hs ρ ρ' a va hr ca ea) e3
  | @funSet _ _ a b ca cb =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (by decide) ev fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact fun va ea => force_ground _ (ih σ m hs ρ ρ' _ va hr ca ea).1
      · exact fS _ cb
    obtain ⟨va, vb, ea, eb, rfl⟩ := mapM_two e2
    rw [den_setOp (by decide) l2]
    exact funSet_setRep h hι (ih σ m hs ρ ρ' a va hr ca ea) (ihS σ m hs ρ ρ' b vb hr cb eb) e3
  | @product _ _ args cargs =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (by decide) ev fun d hd => fS _ (cargs d hd)
    obtain ⟨hl, hv'⟩ := mapM_getElem e2
    rw [den_setOp (by decide) l2]
    exact product_setRep h hι (by simpa using hl) (fun i h1 h2 => by
      simp only [List.getElem_map]
      exact ihS σ m hs ρ ρ' _ _ hr (cargs _ (List.getElem_mem _)) (hv' i (by omega)))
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
        exact ihS σ m hs ρ ρ' _ _ hr (cfs _ (List.getElem_mem _)) (at_ i (by simpa using h2)).1) ev
    rw [hks] at r
    rw [den]; simp only [denFields_eq, List.map_map]
    exact r

mutual
/-- Where ref's evaluator gives a value of an expression of the fragment,
with its names bound to values, every model of TLAPS's axioms gives the
expression that value; of a set expression, the set. -/
theorem ev_sound : ∀ (n N : _root_.Nat) (O R : List _root_.String) (σ : St) (m : Moment U), StRep M ι w.vars σ m →
    ∀ (ρ : Env) (ρ' : Scope U) (e : Expr) (v : Val), EnvRep M ι Δ Δ' w N O R ρ ρ' → Core O R e →
    (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, ev => by simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
  | n + 1, N, O, R, σ, m, hs, ρ, ρ', e, v, hr, ce, ev => by
    change Val.canon <$> (tie Oracle.exec w n).eval σ ρ e = .ok v at ev
    rcases e1 : (tie Oracle.exec w n).eval σ ρ e with _ | v₀
    · rw [e1] at ev; cases ev
    rw [e1] at ev; cases ev
    exact rep_canon h (eval_rep h hι hw hv (fun {O R} => ev_sound n N O R) (fun {O R} => ev_set_sound n N O R) hs hr ce e1)

theorem ev_set_sound : ∀ (n N : _root_.Nat) (O R : List _root_.String) (σ : St) (m : Moment U),
    StRep M ι w.vars σ m → ∀ (ρ : Env) (ρ' : Scope U) (e : Expr) (v : Val), EnvRep M ι Δ Δ' w N O R ρ ρ' →
    SetE O R e → (tie Oracle.exec w n).ev σ ρ e = .ok v → SetRep M ι w v (M.den ρ' e m)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, ev => by simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
  | n + 1, N, O, R, σ, m, hs, ρ, ρ', e, v, hr, cs, ev => by
    change Val.canon <$> (tie Oracle.exec w n).eval σ ρ e = .ok v at ev
    rcases e1 : (tie Oracle.exec w n).eval σ ρ e with _ | v₀
    · rw [e1] at ev; cases ev
    rw [e1] at ev; cases ev
    rcases eval_set_rep h hι hw hv (fun {O R} => ev_sound n N O R) (fun {O R} => ev_set_sound n N O R) hs hr cs e1 with
      r | ⟨⟨L, rfl⟩, hL, r⟩
    · exact .inl (rep_canon h r)
    · exact .inr ⟨⟨L, by unfold Val.canon; rfl⟩, by unfold Val.canon; exact hL, by unfold Val.canon; exact r⟩
end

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
theorem sem_sound {OD : List _root_.String} (hD : DefsRep M ι w.defs Δ' OD) {s : State} {t : Option State}
    (hs : ∀ p ∈ s, p.1 ∈ w.vars ∧ Ground p.2 ∧ M.Wf ι p.2)
    (ht : ∀ t' ∈ t, ∀ p ∈ t', p.1 ∈ w.vars ∧ Ground p.2 ∧ M.Wf ι p.2)
    {e : Expr} (ce : Core OD [] e) {n : _root_.Nat} {v : Val}
    (ev : Ref.sem Oracle.exec w n (.mk s t false) [] e = .ok v) :
    Rep M ι v (M.den Δ' e (M.moment ι s (t.getD s))) := by
  have rep : ∀ (r : State), (∀ p ∈ r, p.1 ∈ w.vars ∧ Ground p.2 ∧ M.Wf ι p.2) → ∀ x v, r.lookup x = some v →
      Rep M ι v (((r.lookup x).map (M.ofVal ι)).getD M.default) := fun r hr x v e => by
    have := hr _ (mem_of_lookup e)
    rw [e]; exact ⟨this.2.1, this.2.2, rfl⟩
  have none_of : ∀ (r : State), (∀ p ∈ r, p.1 ∈ w.vars ∧ Ground p.2 ∧ M.Wf ι p.2) → ∀ x, x ∉ w.vars →
      r.lookup x = none := fun r hr x hx => by
    rcases e : r.lookup x with _ | v
    · rfl
    · exact absurd (hr _ (mem_of_lookup e)).1 hx
  refine ev_sound h hι (Δ := w.defs) rfl hv n n OD [] (.mk s t false) (M.moment ι s (t.getD s))
    ⟨rfl, fun x v e => rep s hs x v (by simpa using e), fun t' et x v e => by subst et; exact rep t' (ht t' rfl) x v e,
      fun x hx => ?_⟩ [] Δ' e v (.nil hD) ce ev
  cases t with
  | none => rfl
  | some t =>
    show ((t.lookup x).map (M.ofVal ι)).getD M.default = ((s.lookup x).map (M.ofVal ι)).getD M.default
    rw [none_of t (ht t rfl) x hx, none_of s hs x hx]
end

end Ref.Spec.Model
