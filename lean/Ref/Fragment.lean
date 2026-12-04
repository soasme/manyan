import Ref.Twin
import Ref.Canon

/-!
# A fragment of the language, by induction

The evaluator's answers for a fragment of the language, by induction
over its expressions (`Frag`, by kind):
- of any kind: `LET x == d IN e` and names defined, as `x == d`; and
  operators with arguments, as `f(x) == d`, applied, each parameter
  bound as the evaluator binds it (an operator for a `LAMBDA` or an
  operator's name); and `IF p THEN a ELSE b`, the branch taken in
  the fragment;
- atoms: literals, names bound to atoms, `+`, `-`, `*`, `\div`, `%`,
  `^` and the minus of integers where they have a value, `f[a]` for `a`
  in `DOMAIN f`, and `CHOOSE x \in S : p` where a member satisfies `p`,
  for χ a choice function (its choice among them, `δ.choose`);
- sets of atoms: names bound to them, enumerated or kept unevaluated,
  set literals of atoms, `\cup`, `\cap`, `\`, `{x \in S : p}`,
  `{e : x \in S}`, `a..b` and `DOMAIN f`;
- functions from atoms to values of one kind (any of these, functions
  too): names bound to them, `[x \in S |-> e]`, records and tuples
  (`r.f` is `r["f"]`), and `[f EXCEPT !p = e, ...]`, each path `p` of
  atoms down functions, its `e` of the kind there for each `@`; and recursive functions
  `f[x \in S] == e` to atoms, Booleans, sets of atoms or sets of sets,
  where a function solves `e` for `f` (`D.fix`);
- sets of sets of atoms, one level: set literals of sets of atoms, `\cup`,
  `\cap`, `\`, `{x \in SS : p}`, `{e : x \in S}` with `e` a set, and
  `CHOOSE x \in SS : p`, a set of atoms;
- Booleans: `=` of two values of one kind (functions and sets of sets
  too), `\in` (of an atom, or of a set in a set of sets), `\subseteq`,
  `/\`, `\/`, `~`, `\A x \in S : p`, `\E x \in S : p` (over a set of
  atoms or of sets of atoms), and `<`, `<=`, `>`, `>=` of integers.

A binder's body is in the fragment for each member of its set, with the
name bound to it (a function's body also with `$self` bound, as the
evaluator applies it). `den` gives each expression its denotation: an
atom, a set of atoms, a proposition, a function, or a set of sets of
atoms (`SetsOf`), from its names'
denotations, and its operators' as functions of their arguments' (`δ`).

The theorem (`Frag.good`): at any depth, an expression of the fragment
is `unknown` or has a value as its denotation says (`Good`, `Fits`); it
is never `undef`. A set is `Atoms`: enumerated, its elements are the
denotation's; and membership in it is `unknown` or answers by the
denotation. A function is `Fcn`: enumerated, its pairs are the
denotation's; kept unevaluated, its body is `unknown` or a value as the
denotation's; and `force` keeps it. `Fits` says, by kind, when a value
is as a denotation says. These are claims about answers only, made at a
level `j` and a depth `k` (`Fits j k`): valid at level `j` for what an
evaluation of depth up to `k` observes, and at level `j - 1` for the
rest. The fragment is claimed so too (`Frag j k`), and holds at each
`(j', k')` below (`Below`, `Frag.mono`). `Frag.sound`, by induction on
the level, then the depth, then the expression, gives an answer at each
depth up to `k` as claimed at `(j, k)`: a value kept unevaluated answers
at level `j` by the theorem one level down. A recursive function's body,
below a depth, applies the function only below it: so by induction on
the level and the depth it is as claimed (`recfcn_fits`; `exF_one`,
`exG_one`: examples). So a Boolean of the fragment answers, where it
answers, its denotation, and two environments whose names denote alike
(one `δ` for both), however their sets are written, give it the same
answer (`Frag.twins`).
-/
namespace Ref

theorem Binder.eq_of_beq {b c : Binder} (h : (b == c) = true) : b = c := by
  cases b <;> cases c <;> first | rfl | exact nomatch h

mutual
/-- Expressions written alike are one. -/
theorem Expr.eq_of_same : ∀ (a : Expr) {b : Expr}, a.same b = true → a = b
  | .bool _, b, h | .int _, b, h | .str _, b, h | .name _, b, h => by
    cases b <;> simp_all [Expr.same]
  | .op _ as, b, h => by
    cases b <;> simp only [Expr.same, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1, Expr.eq_of_sameList as h.2]
  | .bind _ _ s e, b, h => by
    cases b <;> simp only [Expr.same, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [Binder.eq_of_beq h.1.1.1, h.1.1.2, Expr.eq_of_same s h.1.2, Expr.eq_of_same e h.2]
  | .lambda _ e, b, h => by
    cases b <;> simp only [Expr.same, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1, Expr.eq_of_same e h.2]
  | .record as, b, h => by
    cases b <;> simp only [Expr.same, reduceCtorEq] at h
    rw [Expr.eq_of_sameFields as h]
  | .recordSet as, b, h => by
    cases b <;> simp only [Expr.same, reduceCtorEq] at h
    rw [Expr.eq_of_sameFields as h]
  | .except e as, b, h => by
    cases b <;> simp only [Expr.same, Bool.and_eq_true, reduceCtorEq] at h
    rw [Expr.eq_of_same e h.1, Expr.eq_of_sameUpdates as h.2]
  | .letIn _ _ d e, b, h => by
    cases b <;> simp only [Expr.same, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1.1.1, h.1.1.2, Expr.eq_of_same d h.1.2, Expr.eq_of_same e h.2]
  | .case as (some e), b, h => by
    cases b with
    | case bs o =>
      cases o <;> simp only [Expr.same, Bool.and_eq_true, reduceCtorEq] at h
      rw [Expr.eq_of_sameArms as h.1, Expr.eq_of_same e h.2]
    | _ => simp [Expr.same] at h
  | .case as none, b, h => by
    cases b with
    | case bs o =>
      cases o <;> simp only [Expr.same, reduceCtorEq] at h
      rw [Expr.eq_of_sameArms as h]
    | _ => simp [Expr.same] at h
theorem Expr.eq_of_sameList : ∀ (l : List Expr) {l' : List Expr}, Expr.sameList l l' = true → l = l'
  | [], [], _ => rfl
  | a :: l, b :: l', h => by
    simp only [Expr.sameList, Bool.and_eq_true] at h
    rw [Expr.eq_of_same a h.1, Expr.eq_of_sameList l h.2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
theorem Expr.eq_of_sameFields : ∀ (l : List (String × Expr)) {l' : List (String × Expr)}, Expr.sameFields l l' = true → l = l'
  | [], [], _ => rfl
  | (x, a) :: l, (y, b) :: l', h => by
    simp only [Expr.sameFields, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, Expr.eq_of_same a h.1.2, Expr.eq_of_sameFields l h.2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
theorem Expr.eq_of_sameUpdates : ∀ (l : List (List Expr × Expr)) {l' : List (List Expr × Expr)}, Expr.sameUpdates l l' = true → l = l'
  | [], [], _ => rfl
  | (p, a) :: l, (q, b) :: l', h => by
    simp only [Expr.sameUpdates, Bool.and_eq_true] at h
    rw [Expr.eq_of_sameList p h.1.1, Expr.eq_of_same a h.1.2, Expr.eq_of_sameUpdates l h.2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
theorem Expr.eq_of_sameArms : ∀ (l : List (Expr × Expr)) {l' : List (Expr × Expr)}, Expr.sameArms l l' = true → l = l'
  | [], [], _ => rfl
  | (p, a) :: l, (q, b) :: l', h => by
    simp only [Expr.sameArms, Bool.and_eq_true] at h
    rw [Expr.eq_of_same p h.1.1, Expr.eq_of_same a h.1.2, Expr.eq_of_sameArms l h.2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
end

/-- The operators `op` treats apart from the rest. -/
def special : List String :=
  ["IF", "'", "UNCHANGED", "ENABLED", "[]", "<>", "=", "#", "[A]_", "<<A>>_", "~>", "WF_", "SF_"]

theorem op_strict (c : Ctx) {σ ρ o args} (hl : c.lookup ρ o = none) (ho : o ∉ special) :
    c.op σ ρ o args = Ctx.op.strictOp c σ ρ o args := by
  simp only [special, List.mem_cons, List.not_mem_nil, or_false, not_or] at ho
  unfold Ctx.op; rw [hl]
  split
  · simp at *
  · simp at *
  · simp [ho]
  · split <;> simp_all
  · split <;> simp_all
  · rfl

/-- What an expression of the fragment denotes: an atom, a set of atoms
(those a predicate holds of), a proposition, a function (on the atoms
`P` holds of, `G` giving what each maps to), or a set of sets of atoms
(those whose predicate `Q` holds of). -/
inductive D where
  | atom (v : Val)
  | set (P : Val → Prop)
  | prop (p : Prop)
  | fcn (P : Val → Prop) (G : Val → D)
  | sets (Q : (Val → Prop) → Prop)

namespace D
def holds : D → Prop
  | prop p => p
  | _ => False

def mem (v : Val) : D → Prop
  | set P => P v
  | _ => False

/-- `=` between denotations. -/
def eqv : D → D → Prop
  | atom u, atom v => u = v
  | set P, set Q => ∀ v, P v ↔ Q v
  | prop p, prop q => p ↔ q
  | fcn P G, fcn Q H => (∀ v, P v ↔ Q v) ∧ ∀ v, P v → (G v).eqv (H v)
  | sets Q, sets Q' => ∀ P, Q P ↔ Q' P
  | _, _ => False

theorem eqv_refl : ∀ d : D, d.eqv d
  | atom _ => rfl
  | set _ => fun _ => Iff.rfl
  | prop _ => Iff.rfl
  | fcn _ G => ⟨fun _ => Iff.rfl, fun v _ => eqv_refl (G v)⟩
  | sets _ => fun _ => Iff.rfl

/-- `P`'s set is in a set of sets. -/
def memSet (P : Val → Prop) : D → Prop
  | sets Q => Q P
  | _ => False

/-- A set literal: of sets, where its first element is one; else of atoms. -/
def lit : List D → D
  | ds@(set _ :: _) => sets fun P => set P ∈ ds
  | ds => set fun v => atom v ∈ ds

open Classical in
/-- `{e : x \in S}`, `F` giving `e` at each member: a set of sets where
`e` is a set at some member; else of atoms. -/
noncomputable def image (P : Val → Prop) (F : Val → D) : D :=
  if ∃ u, P u ∧ ∃ Q, F u = set Q then sets fun Q => ∃ u, P u ∧ F u = set Q
  else set fun v => ∃ u, P u ∧ F u = atom v

theorem image_atoms {P F} (h : ∀ u, P u → ∃ v, F u = atom v) :
    image P F = set fun v => ∃ u, P u ∧ F u = atom v := by
  unfold image
  rw [if_neg]
  rintro ⟨u, hu, Q, e⟩
  obtain ⟨v, e'⟩ := h u hu
  rw [e] at e'
  cases e'

theorem lit_atoms : ∀ {ds : List D}, (∀ d ∈ ds, ∃ v, d = atom v) → lit ds = set fun v => atom v ∈ ds
  | [], _ => rfl
  | d :: ds, h => by obtain ⟨v, rfl⟩ := h d (.head _); rfl

open Classical in
/-- What the pairs map `v` to, the first's where there are two. -/
noncomputable def tableG (l : List (Val × D)) (v : Val) : D :=
  if h : ∃ d, (v, d) ∈ l then h.choose else prop False

instance : Nonempty D := ⟨prop False⟩

/-- A function on `P` its body maps to itself, if there is one: `body F v`
is the body at `v` with the function `F`. -/
noncomputable def fix (P : Val → Prop) (body : D → Val → D) : Val → D :=
  Classical.epsilon fun G => ∀ v, P v → G v = body (fcn P G) v

theorem fix_spec {P : Val → Prop} {body : D → Val → D} (h : ∃ G, ∀ v, P v → G v = body (fcn P G) v) :
    ∀ v, P v → fix P body v = body (fcn P (fix P body)) v :=
  Classical.epsilon_spec h

open Classical in
/-- `[d EXCEPT !ks = e]`: down the path of keys, the value there replaced
by `F` of it, `F` giving `e` from `@`. -/
noncomputable def update : D → List D → (D → D) → D
  | d, [], F => F d
  | fcn P G, atom u :: ks, F => fcn P fun v => if v = u then (G v).update ks F else G v
  | _, _, _ => prop False

/-- The function of its pairs, enumerated. -/
noncomputable def table (l : List (Val × D)) : D := fcn (· ∈ l.map Prod.fst) (tableG l)

theorem table_unique {v d d'} : ∀ {l : List (Val × D)}, (l.map Prod.fst).Nodup → (v, d) ∈ l → (v, d') ∈ l → d = d'
  | [], _, h, _ => by cases h
  | (k, e) :: l, hn, h, h' => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons, Prod.mk.injEq] at h h'
    rcases h with ⟨rfl, rfl⟩ | h
    · rcases h' with ⟨-, rfl⟩ | h'
      · rfl
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) h') hn.1
    · rcases h' with ⟨rfl, rfl⟩ | h'
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hn.1
      · exact table_unique hn.2 h h'

theorem tableG_eq {l : List (Val × D)} (hn : (l.map Prod.fst).Nodup) {v d} (h : (v, d) ∈ l) :
    tableG l v = d := by
  have he : ∃ d, (v, d) ∈ l := ⟨d, h⟩
  simp only [tableG, he, ↓reduceDIte]
  exact table_unique hn he.choose_spec h

/-- The operators of two integers (`arith`). -/
def intOps : List String := ["+", "-", "*", "\\div", "%", "^", "<", "<=", ">", ">=", ".."]

/-- An operator of integers applied to two, false where it has no
value. -/
def arith (o : String) (m n : Int) : D :=
  match o with
  | "+" => atom (.int (m + n))
  | "-" => atom (.int (m - n))
  | "*" => atom (.int (m * n))
  | "\\div" => if 0 < n then atom (.int (m / n)) else prop False
  | "%" => if 0 < n then atom (.int (m % n)) else prop False
  | "^" => if 0 < n ∨ n = 0 ∧ m ≠ 0 then atom (.int (m ^ n.toNat)) else prop False
  | "<" => prop (m < n)
  | "<=" => prop (m ≤ n)
  | ">" => prop (m > n)
  | ">=" => prop (m ≥ n)
  | ".." => set fun v => ∃ i, v = .int i ∧ m ≤ i ∧ i ≤ n
  | _ => prop False
end D

/-- `v` enumerates the atoms `P` holds of. -/
def Enum (v : Val) (P : Val → Prop) : Prop := ∃ l, v = .set l ∧ (∀ a ∈ l, a.atom) ∧ ∀ a, a ∈ l ↔ P a

/-- The denotations of names, of operators with arguments as functions
of their arguments', and the choice function `CHOOSE` denotes by. -/
structure DEnv where
  val : String → D
  op : String → List D → D
  choose : (Val → Prop) → Val

/-- `δ` with `x` denoting `d`. -/
def DEnv.bind (δ : DEnv) (x : String) (d : D) : DEnv :=
  { δ with val := fun y => if y = x then d else δ.val y }

/-- `δ` with each name of the list denoting its pair's, the first of a
name where there are two. -/
def DEnv.binds (δ : DEnv) : List (String × D) → DEnv
  | [] => δ
  | (x, d) :: l => (δ.binds l).bind x d

/-- `δ` with the operator `f` denoting `F`. -/
def DEnv.bindOp (δ : DEnv) (f : String) (F : List D → D) : DEnv :=
  { δ with op := fun y => if y = f then F else δ.op y }

/-- A tuple's indices, `1..n`. -/
def keys (n : Nat) : List Val := (List.range n).map fun i => Val.int (i + 1 : Nat)

theorem tuple_keys (vs : List Val) : tuple vs = .fcn ((keys vs.length).zip vs) := rfl

/-! ## Denotations -/

mutual
/-- The denotation of an expression, `δ` giving the names theirs. -/
noncomputable def den (δ : DEnv) : Expr → D
  | .bool b => .atom (.bool b)
  | .int n => .atom (.int n)
  | .str s => .atom (.str s)
  | .name x => δ.val x
  | .op "{}" ts => D.lit (dens δ ts)
  | .op "<<>>" ts => D.table ((keys ts.length).zip (dens δ ts))
  | .record fields => D.table (denFields δ fields)
  | .except f us => denUpdates δ (den δ f) us
  | .op "\\cup" [a, b] => match den δ a, den δ b with
    | .sets Q, .sets Q' => .sets fun P => Q P ∨ Q' P
    | da, db => .set fun v => da.mem v ∨ db.mem v
  | .op "\\cap" [a, b] => match den δ a, den δ b with
    | .sets Q, .sets Q' => .sets fun P => Q P ∧ Q' P
    | da, db => .set fun v => da.mem v ∧ db.mem v
  | .op "\\" [a, b] => match den δ a, den δ b with
    | .sets Q, .sets Q' => .sets fun P => Q P ∧ ¬ Q' P
    | da, db => .set fun v => da.mem v ∧ ¬ db.mem v
  | .op "=" [a, b] => .prop ((den δ a).eqv (den δ b))
  | .op "\\in" [a, b] => .prop (match den δ a, den δ b with
    | .atom u, d => d.mem u
    | .set P, .sets Q => Q P
    | _, _ => False)
  | .op "\\subseteq" [a, b] => .prop (∀ v, (den δ a).mem v → (den δ b).mem v)
  | .op "/\\" [p, q] => .prop ((den δ p).holds ∧ (den δ q).holds)
  | .op "\\/" [p, q] => .prop ((den δ p).holds ∨ (den δ q).holds)
  | .op "~" [p] => .prop ¬ (den δ p).holds
  | .op "-." [a] => match den δ a with
    | .atom (.int m) => .atom (.int (-m))
    | _ => .prop False
  | .op "DOMAIN" [f] => match den δ f with
    | .fcn P _ => .set P
    | _ => .prop False
  | .op "app" [f, a] => match den δ f, den δ a with
    | .fcn _ G, .atom u => G u
    | _, _ => .prop False
  | .op o [a, b] =>
    if o ∈ D.intOps then
      match den δ a, den δ b with
      | .atom (.int m), .atom (.int n) => D.arith o m n
      | _, _ => .prop False
    else δ.op o [den δ a, den δ b]
  | .bind .filter x s p => match den δ s with
    | .sets Q => .sets fun P => Q P ∧ (den (δ.bind x (.set P)) p).holds
    | d => .set fun v => d.mem v ∧ (den (δ.bind x (.atom v)) p).holds
  | .bind .map x s e => D.image (fun u => (den δ s).mem u) fun u => den (δ.bind x (.atom u)) e
  | .bind .all x s p => .prop (match den δ s with
    | .sets Q => ∀ P, Q P → (den (δ.bind x (.set P)) p).holds
    | d => ∀ v, d.mem v → (den (δ.bind x (.atom v)) p).holds)
  | .bind .ex x s p => .prop (match den δ s with
    | .sets Q => ∃ P, Q P ∧ (den (δ.bind x (.set P)) p).holds
    | d => ∃ v, d.mem v ∧ (den (δ.bind x (.atom v)) p).holds)
  | .bind .choose x s p => match den δ s with
    | .sets Q => .set fun a => ∃ l,
        δ.choose (fun v => ∃ P, Q P ∧ (den (δ.bind x (.set P)) p).holds ∧ Enum v P) = .set l ∧ a ∈ l
    | d => .atom (δ.choose fun v => d.mem v ∧ (den (δ.bind x (.atom v)) p).holds)
  | .bind .fcn x s e => .fcn (fun v => (den δ s).mem v) fun v => den (δ.bind x (.atom v)) e
  | .bind .recfcn x s e => .fcn (fun v => (den δ s).mem v)
      (D.fix (fun v => (den δ s).mem v) fun F v => den ((δ.bind "$self" F).bind x (.atom v)) e)
  | .op "IF" [p, a, b] => @ite _ (den δ p).holds (Classical.propDecidable _) (den δ a) (den δ b)
  | .letIn x [] d body => den (δ.bind x (den δ d)) body
  | .letIn f ps d body => den (δ.bindOp f fun ds => den (δ.binds (ps.zip ds)) d) body
  | .op o args => δ.op o (dens δ args)
  | _ => .prop False
  termination_by structural e => e
noncomputable def dens (δ : DEnv) : List Expr → List D
  | [] => []
  | e :: es => den δ e :: dens δ es
  termination_by structural es => es
noncomputable def denFields (δ : DEnv) : List (String × Expr) → List (Val × D)
  | [] => []
  | (f, e) :: l => (.str f, den δ e) :: denFields δ l
  termination_by structural l => l
noncomputable def denUpdates (δ : DEnv) (d : D) : List (List Expr × Expr) → D
  | [] => d
  | (path, e) :: us => denUpdates δ (d.update (dens δ path) fun old => den (δ.bind "@" old) e) us
  termination_by structural us => us
end


/-! ## Answers, where there are any -/

/-- `r` is `unknown`, or a value `Φ` holds of: never `undef`. -/
def Good {α} (r : M α) (Φ : α → Prop) : Prop := known r → ∃ a, r = .ok a ∧ Φ a

namespace Good
variable {α β : Type} {Φ : α → Prop} {Ψ : β → Prop}

theorem ok {r : M α} (h : Good r Φ) {a} (e : r = .ok a) : Φ a := by
  obtain ⟨b, e', hb⟩ := h (by rw [e]; intro _ h; cases h)
  rw [e] at e'; cases e'; exact hb

theorem cases {r : M α} (h : Good r Φ) : (∃ a, r = .ok a ∧ Φ a) ∨ ∃ why, r = .error (.unknown why) := by
  rcases r with (why | why) | a
  · obtain ⟨_, e, _⟩ := h (fun _ h => nomatch h); cases e
  · exact .inr ⟨why, rfl⟩
  · exact .inl ⟨a, rfl, h.ok rfl⟩

theorem unknown {why} : Good (.error (.unknown why) : M α) Φ := fun k => absurd rfl (k why)

theorem pure {a : α} (h : Φ a) : Good (Pure.pure a : M α) Φ := fun _ => ⟨a, rfl, h⟩

theorem imp {r : M α} {Φ' : α → Prop} (h : Good r Φ) (f : ∀ a, Φ a → Φ' a) : Good r Φ' := by
  rcases h.cases with ⟨a, rfl, ha⟩ | ⟨why, rfl⟩
  · exact Good.pure (f a ha)
  · exact unknown

theorem bind {m : M α} {f : α → M β} (h : Good m Φ) (hf : ∀ a, Φ a → Good (f a) Ψ) : Good (m >>= f) Ψ := by
  rcases h.cases with ⟨a, rfl, ha⟩ | ⟨why, rfl⟩
  · exact hf a ha
  · exact unknown

theorem map {m : M α} {f : α → β} (h : Good m Φ) (hf : ∀ a, Φ a → Ψ (f a)) : Good (f <$> m) Ψ := by
  rcases h.cases with ⟨a, rfl, ha⟩ | ⟨why, rfl⟩
  · exact Good.pure (hf a ha)
  · exact unknown
end Good

/-- `anyOf` of results each answering a proposition, where it answers. -/
theorem anyOf_good : ∀ l : List (M Bool × Prop), (∀ p ∈ l, Good p.1 (· = true ↔ p.2)) →
    Good (anyOf (l.map Prod.fst)) (· = true ↔ ∃ p ∈ l, p.2)
  | [], _ => Good.pure (by simp)
  | (r, P) :: l, h => by
    have ih := anyOf_good l fun p hp => h p (.tail _ hp)
    rw [List.map_cons, anyOf_cons]
    rcases (h (r, P) (.head _)).cases with ⟨b, rfl, hb⟩ | ⟨why, rfl⟩
    · cases b
      · exact ih.imp fun a ha => by simp at hb; simp [ha, hb]
      · exact Good.pure (by simp at hb; exact ⟨fun _ => ⟨_, .head _, hb⟩, fun _ => rfl⟩)
    · rcases ih.cases with ⟨a, e, ha⟩ | ⟨why', e⟩
      · rw [e]; cases a
        · exact Good.unknown
        · exact Good.pure (by
            obtain ⟨p, hp, hp2⟩ := ha.1 rfl
            exact ⟨fun _ => ⟨p, .tail _ hp, hp2⟩, fun _ => rfl⟩)
      · rw [e]; exact Good.unknown

/-- `strictAll` of results each answering a proposition. -/
theorem strictAll_good : ∀ l : List (M Bool × Prop), (∀ p ∈ l, Good p.1 (· = true ↔ p.2)) →
    Good (strictAll (l.map Prod.fst)) (· = true ↔ ∀ p ∈ l, p.2)
  | [], _ => by simp [strictAll]; exact Good.pure (by simp)
  | (r, P) :: l, h => by
    rw [List.map_cons, strictAll_cons]
    exact (h _ (.head _)).bind fun b hb => (strictAll_good l fun p hp => h p (.tail _ hp)).bind
      fun c hc => Good.pure (by
        simp only [Bool.and_eq_true, hb, hc, List.mem_cons, forall_eq_or_imp])

open Classical in
/-- `allOf`, as `strictAll`. -/
theorem allOf_good (l : List (M Bool × Prop)) (h : ∀ p ∈ l, Good p.1 (· = true ↔ p.2)) :
    Good (allOf (l.map Prod.fst)) (· = true ↔ ∀ p ∈ l, p.2) := by
  unfold allOf
  have := anyOf_good (l.map fun p => ((! ·) <$> p.1, ¬ p.2)) fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (h q hq).map fun b hb => by cases b <;> simp_all
  have e : (l.map Prod.fst).map (fun r => (! ·) <$> r) =
      (l.map fun p => ((! ·) <$> p.1, ¬ p.2)).map Prod.fst := by simp
  rw [e]
  refine this.map fun b hb => ?_
  have key : (∃ p ∈ l.map (fun p => ((! ·) <$> p.1, ¬ p.2)), p.2) ↔ ∃ q ∈ l, ¬ q.2 := by
    simp only [List.mem_map]
    exact ⟨fun ⟨_, ⟨q, hq, e⟩, h⟩ => ⟨q, hq, by subst e; exact h⟩, fun ⟨q, hq, h⟩ => ⟨_, ⟨q, hq, rfl⟩, h⟩⟩
  rw [key] at hb
  cases b <;> simp only [Bool.not_false, Bool.not_true, true_iff, Bool.false_eq_true, false_iff] at hb ⊢
  · intro q hq; exact Classical.byContradiction fun h => hb ⟨q, hq, h⟩
  · obtain ⟨q, hq, h⟩ := hb; exact fun h' => h (h' q hq)

theorem filterAuxM_good {p : Val → M Bool} {Q : Val → Prop} : ∀ (l acc : List Val),
    (∀ v ∈ l, Good (p v) (· = true ↔ Q v)) →
    Good (List.filterAuxM p l acc) (fun r => ∀ v, v ∈ r ↔ v ∈ acc ∨ (v ∈ l ∧ Q v))
  | [], acc, _ => Good.pure (by simp)
  | a :: l, acc, h => by
    simp only [List.filterAuxM]
    refine (h a (.head _)).bind fun b hb => (filterAuxM_good l _ fun v hv => h v (.tail _ hv)).imp
      fun r hr v => ?_
    rw [hr v]
    cases b <;> by_cases e : v = a <;> simp_all

/-- `filterM`, with what each element answered. -/
theorem filterAuxM_split {p : Val → M Bool} {Φ : Val → Bool → Prop} : ∀ (l acc : List Val),
    (∀ v ∈ l, Good (p v) (Φ v)) →
    Good (List.filterAuxM p l acc) (fun r => (∀ v ∈ r, v ∈ acc ∨ (v ∈ l ∧ Φ v true)) ∧
      (∀ v ∈ acc, v ∈ r) ∧ ∀ v ∈ l, v ∈ r ∨ Φ v false)
  | [], acc, _ => Good.pure ⟨fun _ h => .inl h, fun _ h => h, fun _ h => nomatch h⟩
  | a :: l, acc, h => by
    simp only [List.filterAuxM]
    refine (h a (.head _)).bind fun b hb => (filterAuxM_split l _ fun v hv => h v (.tail _ hv)).imp
      fun r ⟨r1, r2, r3⟩ => ⟨fun v hv => ?_, fun v hv => r2 v (by cases b <;> simp [hv]), fun v hv => ?_⟩
    · rcases r1 v hv with h' | ⟨hl, hΦ⟩
      · cases b
        · exact .inl (by simpa using h')
        · simp only [cond_true, List.mem_cons] at h'
          rcases h' with rfl | h'
          · exact .inr ⟨.head _, hb⟩
          · exact .inl h'
      · exact .inr ⟨.tail _ hl, hΦ⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · cases b
        · exact .inr hb
        · exact .inl (r2 _ (by simp))
      · exact r3 v hv

theorem filterM_split {p : Val → M Bool} {Φ : Val → Bool → Prop} {l : List Val}
    (h : ∀ v ∈ l, Good (p v) (Φ v)) :
    Good (l.filterM p) (fun r => (∀ v ∈ r, v ∈ l ∧ Φ v true) ∧ ∀ v ∈ l, v ∈ r ∨ Φ v false) := by
  unfold List.filterM
  exact (filterAuxM_split l [] h).bind fun r ⟨r1, _, r3⟩ => Good.pure
    ⟨fun v hv => (r1 v (List.mem_reverse.1 hv)).resolve_left List.not_mem_nil,
     fun v hv => (r3 v hv).imp_left List.mem_reverse.2⟩

/-- `a && b`, each where it answers, where it answers. -/
theorem and_ok {a b : M Bool} {A B : Prop} (ha : Good a (· = true ↔ A)) (hb : A → Good b (· = true ↔ B))
    (hk : known (do pure ((← a) && (← b)) : M Bool)) : (do pure ((← a) && (← b)) : M Bool) = .ok true ↔ A ∧ B := by
  have known_of : ∀ {e : Err}, (∀ why, (Except.error e : M Bool) ≠ .error (.unknown why)) → ∀ {Φ},
      Good (Except.error e : M Bool) Φ → False := fun he _ h => by obtain ⟨_, h, _⟩ := h he; cases h
  cases a with
  | error e => exact (known_of (fun why h => hk why (by cases h; rfl)) ha).elim
  | ok x =>
    obtain ⟨_, h, hx⟩ := ha fun _ h => by cases h
    cases h
    cases x
    · have nA : ¬ A := fun h => by simp at hx; exact hx h
      refine ⟨fun h => ?_, fun h => absurd h.1 nA⟩
      cases b <;> simp [bind, Except.bind, pure, Except.pure] at h
    · have hA := hx.1 rfl
      cases b with
      | error e => exact (known_of (fun why h => hk why (by cases h; rfl)) (hb hA)).elim
      | ok t =>
        obtain ⟨_, h, ht⟩ := hb hA fun _ h => by cases h
        cases h
        simp only [bind, Except.bind, pure, Except.pure, Bool.true_and, Except.ok.injEq]
        exact ht.trans ⟨fun h => ⟨hA, h⟩, fun h => h.2⟩

theorem filterM_good {p : Val → M Bool} {Q : Val → Prop} {l : List Val}
    (h : ∀ v ∈ l, Good (p v) (· = true ↔ Q v)) :
    Good (l.filterM p) (fun r => ∀ v, v ∈ r ↔ v ∈ l ∧ Q v) := by
  unfold List.filterM
  exact (filterAuxM_good l [] h).bind fun r hr => Good.pure fun v => by simp [hr v]

/-- `vs` are values of `l`, one by one. -/
def Zip {α β : Type} (Φ : α → β → Prop) (l : List α) (vs : List β) : Prop :=
  vs.length = l.length ∧ ∀ p ∈ l.zip vs, Φ p.1 p.2

theorem mem_zip_left {α β : Type} : ∀ {l : List α} {l' : List β}, l'.length = l.length →
    ∀ {a}, a ∈ l → ∃ b, (a, b) ∈ l.zip l'
  | [], _, _, _, h => by cases h
  | _ :: _, [], e, _, _ => by cases e
  | a' :: l, b' :: l', e, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨b', .head _⟩
    · obtain ⟨b, hb⟩ := mem_zip_left (by simpa using e) h; exact ⟨b, .tail _ hb⟩

theorem mem_zip_right {α β : Type} : ∀ {l : List α} {l' : List β}, l'.length = l.length →
    ∀ {b}, b ∈ l' → ∃ a, (a, b) ∈ l.zip l'
  | _, [], _, _, h => by cases h
  | [], _ :: _, e, _, _ => by cases e
  | a' :: l, b' :: l', e, b, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a', .head _⟩
    · obtain ⟨a, ha⟩ := mem_zip_right (by simpa using e) h; exact ⟨a, .tail _ ha⟩

/-- Through a list in the middle. -/
theorem mem_zip3 {α β γ : Type} : ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ}, l₂.length = l₁.length →
    l₃.length = l₂.length → ∀ {a c}, (a, c) ∈ l₁.zip l₃ → ∃ b, (a, b) ∈ l₁.zip l₂ ∧ (b, c) ∈ l₂.zip l₃
  | [], _, _, _, _, _, _, h => by cases h
  | _ :: _, [], _, e, _, _, _, _ => by cases e
  | _ :: _, _ :: _, [], _, e, _, _, _ => by cases e
  | a' :: l₁, b' :: l₂, c' :: l₃, e₁, e₂, a, c, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨b', .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨b, h1, h2⟩ := mem_zip3 (by simpa using e₁) (by simpa using e₂) h
      exact ⟨b, .inr h1, .inr h2⟩

theorem Zip.left {α β : Type} {Φ : α → β → Prop} {l vs} (h : Zip Φ l vs) : ∀ a ∈ l, ∃ b ∈ vs, Φ a b :=
  fun _ ha => let ⟨b, hb⟩ := mem_zip_left h.1 ha; ⟨b, (List.of_mem_zip hb).2, h.2 _ hb⟩

theorem Zip.right {α β : Type} {Φ : α → β → Prop} {l vs} (h : Zip Φ l vs) : ∀ b ∈ vs, ∃ a ∈ l, Φ a b :=
  fun _ hb => let ⟨a, ha⟩ := mem_zip_right h.1 hb; ⟨a, (List.of_mem_zip ha).1, h.2 _ ha⟩

theorem Zip.map {α β γ : Type} {Φ : α → β → Prop} {f : α → γ} {g : β → γ} (hk : ∀ a b, Φ a b → g b = f a) :
    ∀ {l vs}, Zip Φ l vs → vs.map g = l.map f
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h.1
  | _ :: _, [], h => by cases h.1
  | a :: l, b :: vs, h => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨hk a b (h.2 _ (.head _)), Zip.map hk ⟨by simpa using h.1, fun p hp => h.2 p (.tail _ hp)⟩⟩

theorem nodup_map {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) {l : List α} (h : l.Nodup) :
    (l.map f).Nodup :=
  List.pairwise_map.2 (h.imp fun hne e => hne (hf _ _ e))

theorem mapM_good {α β : Type} {f : α → M β} {Φ : α → β → Prop} : ∀ {l : List α}, (∀ a ∈ l, Good (f a) (Φ a)) →
    Good (l.mapM f) (Zip Φ l)
  | [], _ => by rw [List.mapM_nil]; exact Good.pure ⟨rfl, by simp⟩
  | a :: l, h => by
    rw [List.mapM_cons]
    refine (h a (.head _)).bind fun b hb => (mapM_good fun a' ha' => h a' (.tail _ ha')).bind
      fun bs ⟨e, hz⟩ => Good.pure ⟨by simp [e], fun p hp => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hb
    · exact hz p hp

section
variable {χ : (Val → Prop) → Val} {w : World}

/-- `=` with an atom, at any depth, where it answers. -/
theorem eq_good (k) {u : Val} (hu : u.atom) (v) :
    Good ((tie (.classical χ) w k).eq v u) (· = true ↔ v = u) := by
  cases k with
  | zero => exact Good.unknown
  | succ i =>
    rw [tie_eq]
    obtain ⟨b, hb⟩ := equal_atom_ok (tie (.classical χ) w i) (tie_O ..) hu v
    have hO : (tie (.classical χ) w i).O.Apart := by rw [tie_O]; exact apart_classical χ
    have := equal_atom _ hO hu v
    rw [hb] at this ⊢
    exact Good.pure (by simpa using this)

theorem anyOf_eq_good (k) {l : List Val} (hl : ∀ u ∈ l, u.atom) (v) :
    Good (anyOf (l.map ((tie (.classical χ) w k).eq v))) (· = true ↔ v ∈ l) := by
  have := anyOf_good (l.map fun u => ((tie (.classical χ) w k).eq v u, v = u)) fun p hp => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
    exact eq_good k (hl u hu) v
  have e : (l.map fun u => ((tie (.classical χ) w k).eq v u, v = u)).map Prod.fst =
      l.map ((tie (.classical χ) w k).eq v) := by simp
  rw [e] at this
  refine this.imp fun b hb => hb.trans ⟨fun ⟨p, hp, h⟩ => ?_, fun h => ⟨_, List.mem_map.2 ⟨v, h, rfl⟩, rfl⟩⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
  exact (show v = u from h) ▸ hu

/-- `mkSet` of atoms, where it answers, enumerates them. -/
theorem mkSet_good (k) {vs : List Val} (hv : ∀ u ∈ vs, u.atom) :
    Good ((tie (.classical χ) w k).mkSet vs) (fun R => ∃ z, R = .set z ∧ ∀ v, v ∈ z ↔ v ∈ vs) := by
  unfold Ctx.mkSet
  split
  · exact Good.unknown
  have : ∀ (vs out : List Val), (∀ u ∈ vs, u.atom) → (∀ u ∈ out, u.atom) →
      Good (vs.foldlM (fun out v => do
        pure (if ← anyOf (out.map ((tie (.classical χ) w k).eq v)) then out else out ++ [v])) out)
        (fun r => ∀ v, v ∈ r ↔ v ∈ out ∨ v ∈ vs) := by
    intro vs
    induction vs with
    | nil => intro out _ _; exact Good.pure (by simp)
    | cons a vs ih =>
      intro out hv ho
      rw [List.foldlM_cons]
      refine Good.bind (Φ := fun r : List Val => (∀ u ∈ r, u.atom) ∧ ∀ v, v ∈ r ↔ v ∈ out ∨ v = a)
        ((anyOf_eq_good k ho a).bind fun b hb => Good.pure ?_) fun r ⟨hr, hm⟩ =>
          (ih r (fun u hu => hv u (.tail _ hu)) hr).imp fun r' h' v => by
            rw [h', hm]; simp [or_assoc]
      cases b
      · refine ⟨fun u hu => ?_, fun v => by simp⟩
        rcases List.mem_append.1 hu with h | h
        · exact ho u h
        · rw [List.mem_singleton.1 h]; exact hv a (.head _)
      · exact ⟨ho, fun v => ⟨.inl, fun h => h.elim id fun e => e ▸ hb.1 rfl⟩⟩
  exact (this vs [] hv (by simp)).map fun r hr => ⟨r, rfl, fun v => by simp [hr v]⟩

open Classical in
/-- The classical `\A` over a set kept unevaluated, where it answers. -/
theorem classical_all_good {mem p : Val → M Bool} {P Q : Val → Prop}
    (hm : ∀ v, Good (mem v) (· = true ↔ P v)) (hp : ∀ v, P v → Good (p v) (· = true ↔ Q v)) :
    Good ((Oracle.classical χ).all mem p) (· = true ↔ ∀ v, P v → Q v) := by
  simp only [Oracle.classical]
  split
  · rename_i hc
    obtain ⟨hd, hk⟩ := hc
    have hmem : ∀ v, mem v = .ok true ↔ P v := fun v => by
      obtain ⟨a, e, ha⟩ := hm v (hd v); rw [e, ← ha]; simp
    have hpv : ∀ v, P v → ∃ b, p v = .ok b ∧ (b = true ↔ Q v) := fun v hv =>
      hp v hv (hk v ((hmem v).2 hv))
    split
    rotate_left
    · rename_i hn
      exact absurd (fun v e => by
        obtain ⟨b, e', -⟩ := hpv v ((hmem v).1 e); rw [e']; cases b <;> simp) hn
    refine Good.pure ?_
    simp only [decide_eq_true_eq]
    refine forall_congr' fun v => ?_
    rw [hmem v]
    refine ⟨fun h hv => ?_, fun h hv => ?_⟩
    · obtain ⟨b, e, hb⟩ := hpv v hv; rw [e] at h; cases h hv; exact hb.1 rfl
    · obtain ⟨b, e, hb⟩ := hpv v hv; rw [e, hb.2 (h hv)]
  · exact Good.unknown

open Classical in
/-- The classical `=` of sets, one kept unevaluated, where it answers. -/
theorem classical_same_good {a b : Val → M Bool} {P Q : Val → Prop}
    (ha : ∀ v, Good (a v) (· = true ↔ P v)) (hb : ∀ v, Good (b v) (· = true ↔ Q v)) :
    Good ((Oracle.classical χ).same a b) (· = true ↔ ∀ v, P v ↔ Q v) := by
  simp only [Oracle.classical]
  split
  · rename_i hc
    obtain ⟨hda, hdb⟩ := hc
    have h1 : ∀ v, a v = .ok true ↔ P v := fun v => by
      obtain ⟨x, e, hx⟩ := ha v (hda v); rw [e, ← hx]; simp
    have h2 : ∀ v, b v = .ok true ↔ Q v := fun v => by
      obtain ⟨x, e, hx⟩ := hb v (hdb v); rw [e, ← hx]; simp
    exact Good.pure (by simp only [decide_eq_true_eq, h1, h2])
  · exact Good.unknown

end

/-! ## Sets of atoms -/

section
variable {χ : (Val → Prop) → Val} {w : World}

variable (χ w) in
/-- `S` is a set of atoms, those `P` holds of: enumerated, its elements
are they; and membership in it, at each depth up to `N`, is `unknown`
or answers by `P`. -/
def Atoms (N : Nat) (S : Val) (P : Val → Prop) : Prop :=
  S.isSet ∧ (∀ s, S = .lazy s → s.infinite = false) ∧ (∀ v, P v → v.atom) ∧
    (∀ l, S = .set l → ∀ v, v ∈ l ↔ P v) ∧
    ∀ k ≤ N, ∀ v, Good ((tie (.classical χ) w k).mem v S) (· = true ↔ P v)

theorem Atoms.mem {N S P} (h : Atoms χ w N S P) {k} (hk : k ≤ N) (v) :
    Good ((tie (.classical χ) w k).mem v S) (· = true ↔ P v) := h.2.2.2.2 k hk v

theorem Atoms.mono {N' S P} (h : Atoms χ w N S P) (hN : N' ≤ N) : Atoms χ w N' S P :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun k hk => h.2.2.2.2 k (Nat.le_trans hk hN)⟩

theorem Atoms.isSet {S P} (h : Atoms χ w N S P) : S.isSet := h.1

theorem Atoms.congr {S P P'} (h : Atoms χ w N S P) (e : ∀ v, P v ↔ P' v) : Atoms χ w N S P' := by
  have : P = P' := funext fun v => propext (e v)
  exact this ▸ h

/-- An enumerated set of atoms. -/
theorem atoms_set {l : List Val} {P : Val → Prop} (hP : ∀ v, P v → v.atom) (hl : ∀ v, v ∈ l ↔ P v) :
    Atoms χ w N (.set l) P := by
  refine ⟨rfl, (fun _ h => nomatch h), hP, (fun _ h => by cases h; exact hl), fun k hk v => ?_⟩
  cases k with
  | zero => exact Good.unknown
  | succ j =>
    rw [tie_mem]; unfold Ctx.member
    exact (anyOf_eq_good j (fun u hu => hP u ((hl u).1 hu)) v).imp fun b hb => hb.trans (hl v)

/-- `A \cup B` kept unevaluated. -/
theorem atoms_cup {A B P Q} (hA : Atoms χ w N A P) (hB : Atoms χ w N B Q) :
    Atoms χ w N (.lazy (.cup A B)) fun v => P v ∨ Q v := by
  refine ⟨rfl, ?_, fun v h => h.elim (hA.2.2.1 v) (hB.2.2.1 v), (fun _ h => nomatch h), fun k hk v => ?_⟩
  · rintro _ ⟨⟩
    have := hA.2.1; have := hB.2.1; have := hA.1; have := hB.1
    cases A <;> cases B <;> simp_all [Lazy.infinite, Val.isSet]
  · cases k with
    | zero => exact Good.unknown
    | succ j =>
      have := anyOf_good [((tie (.classical χ) w j).mem v A, P v), ((tie (.classical χ) w j).mem v B, Q v)]
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨hA.mem (by omega) v, hB.mem (by omega) v⟩)
      exact this.imp fun b hb => by simpa using hb

/-- `A \ B` kept unevaluated. -/
theorem atoms_diff {A B P Q} (hA : Atoms χ w N A P) (hB : Atoms χ w N B Q) :
    Atoms χ w N (.lazy (.diff A B)) fun v => P v ∧ ¬ Q v := by
  refine ⟨rfl, ?_, fun v h => hA.2.2.1 v h.1, (fun _ h => nomatch h), fun k hk v => ?_⟩
  · rintro _ ⟨⟩
    have := hA.2.1; have := hA.1
    cases A <;> cases B <;> simp_all [Lazy.infinite, Val.isSet]
  · cases k with
    | zero => exact Good.unknown
    | succ j =>
      change Good (do pure ((← _) && !(← _)) : M Bool) _
      exact (hA.mem (by omega) v).bind fun a ha => (hB.mem (by omega) v).bind fun c hc => Good.pure (by
        show _ ↔ P v ∧ ¬ Q v
        rw [← ha, ← hc]; cases a <;> cases c <;> simp)

/-- Enumerating a sublist of atoms. -/
theorem atoms_mkSet {k vs P} (hP : ∀ v, P v → v.atom) (hv : ∀ v, v ∈ vs ↔ P v) :
    Good ((tie (.classical χ) w k).mkSet vs) (Atoms χ w N · P) :=
  (mkSet_good k fun u hu => hP u ((hv u).1 hu)).imp fun _ ⟨_, e, hz⟩ =>
    e ▸ atoms_set hP fun v => (hz v).trans (hv v)

theorem strict2_cup (k) {A B P Q} (hA : Atoms χ w N A P) (hB : Atoms χ w N B Q) :
    Good ((tie (.classical χ) w k).strict2 "\\cup" A B) (Atoms χ w N · fun v => P v ∨ Q v) := by
  simp only [Ctx.strict2]
  split
  · exact atoms_mkSet (fun v h => h.elim (hA.2.2.1 v) (hB.2.2.1 v))
      (fun v => by rw [List.mem_append, hA.2.2.2.1 _ rfl, hB.2.2.2.1 _ rfl])
  · simp only [hA.isSet, hB.isSet, Bool.and_self, ite_true]
    exact Good.pure (atoms_cup hA hB)

theorem strict2_diff (k) (hk : k ≤ N) {A B P Q} (hA : Atoms χ w N A P) (hB : Atoms χ w N B Q) :
    Good ((tie (.classical χ) w k).strict2 "\\" A B) (Atoms χ w N · fun v => P v ∧ ¬ Q v) := by
  simp only [Ctx.strict2]
  split
  · simp only [hB.isSet, Bool.not_true, Bool.false_eq_true, ite_false]
    refine (filterM_good (Q := fun v => ¬ Q v) fun v _ => (hB.mem hk v).map fun b hb => ?_).bind
      fun r hr => atoms_mkSet (fun v h => hA.2.2.1 v h.1) fun v => by rw [hr, hA.2.2.2.1 _ rfl]
    cases b <;> simp_all
  · simp only [hA.isSet, hB.isSet, Bool.and_self, ite_true]
    exact Good.pure (atoms_diff hA hB)

theorem strict2_cap (k) (hk : k ≤ N) {A B P Q} (hA : Atoms χ w N A P) (hB : Atoms χ w N B Q) :
    Good ((tie (.classical χ) w k).strict2 "\\cap" A B) (Atoms χ w N · fun v => P v ∧ Q v) := by
  simp only [Ctx.strict2]
  split
  · exact (filterM_good fun v _ => hB.mem hk v).bind fun r hr =>
      atoms_mkSet (fun v h => hA.2.2.1 v h.1) fun v => by rw [hr, hA.2.2.2.1 _ rfl]
  · exact (filterM_good fun v _ => hA.mem hk v).bind fun r hr =>
      atoms_mkSet (fun v h => hA.2.2.1 v h.1) fun v => by rw [hr, hB.2.2.2.1 _ rfl, and_comm]
  · simp only [hA.isSet, hB.isSet, Bool.and_self, ite_true]
    exact Good.pure ((atoms_diff hA (atoms_diff hA hB)).congr fun v => by
      constructor
      · rintro ⟨p, h⟩; exact ⟨p, Classical.byContradiction fun q => h ⟨p, q⟩⟩
      · rintro ⟨p, q⟩; exact ⟨p, fun h => h.2 q⟩)

/-- `S = T` of sets of atoms, where it answers. -/
theorem equal_good (k) (hk : k ≤ N) {S T P Q} (hS : Atoms χ w N S P) (hT : Atoms χ w N T Q) :
    Good ((tie (.classical χ) w k).equal S T) (· = true ↔ ∀ v, P v ↔ Q v) := by
  have hO : (tie (.classical χ) w k).O = .classical χ := tie_O ..
  have same : Good ((tie (.classical χ) w k).O.same ((tie (.classical χ) w k).mem · S)
      ((tie (.classical χ) w k).mem · T)) (· = true ↔ ∀ v, P v ↔ Q v) := by
    rw [hO]; exact classical_same_good (hS.mem hk) (hT.mem hk)
  unfold Ctx.equal
  split
  case h_5 x y =>
    have hx := hS.2.2.2.1 x rfl
    have hy := hT.2.2.2.1 y rfl
    have := allOf_good ((x.map fun u => ((tie (.classical χ) w k).mem u (.set y), Q u)) ++
        (y.map fun u => ((tie (.classical χ) w k).mem u (.set x), P u))) (by
      intro p hp
      rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
      · exact hT.mem hk u
      · exact hS.mem hk u)
    simp only [List.map_append, List.map_map] at this
    refine this.imp fun b hb => hb.trans ⟨fun h v => ?_, fun h p hp => ?_⟩
    · rw [← hx, ← hy]
      exact ⟨fun hv => (hy v).2 (h _ (List.mem_append_left _ (List.mem_map.2 ⟨v, hv, rfl⟩))),
        fun hv => (hx v).2 (h _ (List.mem_append_right _ (List.mem_map.2 ⟨v, hv, rfl⟩)))⟩
    · rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
      · exact (h u).1 ((hx u).1 hu)
      · exact (h u).2 ((hy u).1 hu)
  case h_7 =>
    simp only [isFcn_of_isSet hS.isSet, Bool.false_and, hS.isSet, hT.isSet, Bool.and_self, ite_true,
      Bool.false_eq_true, ite_false]
    split
    · exact absurd (hS.2.1 _ rfl) (by simp [Lazy.infinite])
    · exact absurd (hS.2.1 _ rfl) (by simp [Lazy.infinite])
    · exact absurd (hS.2.1 _ rfl) (by simp [Lazy.infinite])
    · rw [hS.2.1 _ rfl]; exact same
    · rw [hT.2.1 _ rfl]; exact same
    · exact same
  all_goals exact absurd hS.isSet (by simp [Val.isSet])

end

section
variable {χ : (Val → Prop) → Val} {w : World}

/-- `\A v \in S : p v` over a set of atoms, where it answers. -/
theorem all_good (k) (hk : k ≤ N) {S P} (hS : Atoms χ w N S P) {p : Val → M Bool} {Q : Val → Prop}
    (hp : ∀ v, P v → Good (p v) (· = true ↔ Q v)) :
    Good ((tie (.classical χ) w k).all S p) (· = true ↔ ∀ v, P v → Q v) := by
  unfold Ctx.all
  split
  case h_1 l =>
    have hl := hS.2.2.2.1 l rfl
    have := strictAll_good (l.map fun v => (p v, Q v)) fun q hq => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq; exact hp v ((hl v).1 hv)
    have e : (l.map fun v => (p v, Q v)).map Prod.fst = l.map p := by simp
    rw [e] at this
    exact this.imp fun b hb => hb.trans ⟨fun h v hv => h _ (List.mem_map.2 ⟨v, (hl v).2 hv, rfl⟩),
      fun h q hq => by obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq; exact h v ((hl v).1 hv)⟩
  all_goals first
    | (rw [tie_O]; exact classical_all_good (hS.mem hk) hp)
    | exact absurd hS.isSet (by simp [Val.isSet])

/-- `{x \in S : p}` kept unevaluated. -/
theorem atoms_filter {S P x p ρ σ} {Q : Val → Prop} (hS : Atoms χ w N S P)
    (hp : ∀ v, P v → ∀ k < N, Good ((tie (.classical χ) w k).ev σ ((x, .val v) :: ρ) p >>= asBool)
      (· = true ↔ Q v)) :
    Atoms χ w N (.lazy (.filter S x p ρ σ)) fun v => P v ∧ Q v := by
  refine ⟨rfl, (fun _ h => by cases h; rfl), fun v h => hS.2.2.1 v h.1, (fun _ h => nomatch h),
    fun k hk v => ?_⟩
  cases k with
  | zero => exact Good.unknown
  | succ j =>
    rw [tie_mem]; unfold Ctx.member
    refine (hS.mem (by omega) v).bind fun b hb => ?_
    cases b
    · exact Good.pure (by simp only [Bool.false_eq_true, false_iff] at hb ⊢; exact fun h => hb h.1)
    · exact (hp v (hb.1 rfl) j (by omega)).imp fun c hc => hc.trans ⟨fun q => ⟨hb.1 rfl, q⟩, And.right⟩

theorem canon_atom {a : Val} (h : a.atom) : a.canon = a := by
  cases a <;> simp_all [Val.atom] <;> unfold Val.canon <;> rfl

theorem ground_atom {a : Val} (h : a.atom) : a.ground := by
  cases a <;> simp_all [Val.atom] <;> unfold Val.ground <;> rfl

theorem mem_canon_atoms {l : List Val} (hl : ∀ u ∈ l, u.atom) (v) :
    v ∈ sortBy Val.code (l.attach.map fun ⟨a, _⟩ => a.canon) ↔ v ∈ l := by
  have hm : ∀ v, v ∈ l.attach.map (fun ⟨a, _⟩ => a.canon) ↔ v ∈ l := fun v => by
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨a, ha, e⟩ => by rw [← e, canon_atom (hl a ha)]; exact ha, fun hv => ⟨v, hv, canon_atom (hl v hv)⟩⟩
  refine ⟨fun hv => (hm v).1 (mem_sortBy _ hv), fun hv => ?_⟩
  obtain ⟨b, hb, e⟩ := sortBy_complete Val.code ((hm v).2 hv)
  have hb' := (hm b).1 (mem_sortBy _ hb)
  rwa [code_inj (ground_atom (hl b hb')) (ground_atom (hl v hv)) e] at hb

/-- The evaluator puts a value in order: still the same set of atoms. -/
theorem Atoms.canon {S P} (h : Atoms χ w N S P) : Atoms χ w N S.canon P := by
  cases S with
  | set l =>
    rw [canon_set]
    have hl := h.2.2.2.1 l rfl
    have ha : ∀ u ∈ l, u.atom := fun u hu => h.2.2.1 u ((hl u).1 hu)
    exact atoms_set h.2.2.1 fun v => by rw [mem_canon_atoms ha, hl]
  | lazy s => unfold Val.canon; exact h
  | _ => cases h.1

theorem force_pure (c : Ctx) {v : Val} (h : v.atom ∨ v.isSet) : c.force v = pure v := by
  unfold Ctx.force; split
  · rcases h with h | h <;> simp [Val.isSet, Val.atom] at h
  · rfl

/-! ## Functions from atoms -/

theorem lookupIn_good (k) {a : Val} : ∀ {g : List (Val × Val)}, (∀ p ∈ g, p.1.atom) →
    a ∈ g.map Prod.fst → Good ((tie (.classical χ) w k).lookupIn a g) fun R => (a, R) ∈ g
  | [], _, h => by cases h
  | (u, v) :: g, hg, h => by
    unfold Ctx.lookupIn
    refine (eq_good k (hg _ (.head _)) a).bind fun b hb => ?_
    cases b
    · have hne : a ≠ u := fun e => by simp only [Bool.false_eq_true, false_iff] at hb; exact hb e
      have h' : a ∈ g.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h; exact h.resolve_left hne
      exact (lookupIn_good k (fun p hp => hg p (.tail _ hp)) h').imp fun R hR => .tail _ hR
    · obtain rfl := hb.1 rfl
      exact Good.pure (.head _)

/-- Folding a list onto the end of another, a step at a time. -/
theorem foldlM_append {α : Type} {f : List α → α → M (List α)} {I : List α → Prop}
    (hf : ∀ out p rest, I (out ++ p :: rest) → Good (f out p) (· = out ++ [p])) :
    ∀ (g out : List α), I (out ++ g) → Good (g.foldlM f out) (· = out ++ g)
  | [], out, _ => Good.pure (by simp)
  | p :: g, out, hI => by
    rw [List.foldlM_cons]
    refine (hf out p g hI).bind fun out' e => ?_
    subst e
    exact (foldlM_append hf g (out ++ [p]) (by simpa using hI)).imp fun r e => by simp [e]

/-- `mkFcn` of pairs with distinct atoms as keys, where it answers. -/
theorem mkFcn_good (k) {g : List (Val × Val)} (ha : ∀ p ∈ g, p.1.atom) (hn : (g.map Prod.fst).Nodup) :
    Good ((tie (.classical χ) w k).mkFcn g) (· = .fcn g) := by
  unfold Ctx.mkFcn
  refine (foldlM_append (I := fun l => (∀ p ∈ l, p.1.atom) ∧ (l.map Prod.fst).Nodup) ?_ g []
    ⟨by simpa using ha, by simpa using hn⟩).map fun _ e => by simp [e]
  rintro out ⟨u, v⟩ rest ⟨ha', hn'⟩
  have hu : u ∉ out.map Prod.fst := by
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hn'
    exact fun h => hn'.2.2 _ h _ (.head _) rfl
  have e : (out.map fun (p : Val × Val) => match p with | (k', _) => (tie (.classical χ) w k).eq u k') =
      (out.map Prod.fst).map ((tie (.classical χ) w k).eq u) := by
    rw [List.map_map]; rfl
  simp only [e]
  refine (anyOf_eq_good k (fun x hx => ?_) u).bind fun b hb => ?_
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact ha' p (List.mem_append_left _ hp)
  · cases b
    · exact Good.pure rfl
    · exact absurd (hb.1 rfl) hu

/-- Pairs of each element and its image. -/
theorem mapM_pairs {f : Val → M Val} {Φ : Val → Val → Prop} : ∀ {l : List Val}, (∀ v ∈ l, Good (f v) (Φ v)) →
    Good (l.mapM fun v => do pure (v, ← f v)) fun g => g.map Prod.fst = l ∧ ∀ p ∈ g, Φ p.1 p.2
  | [], _ => Good.pure ⟨rfl, fun _ h => nomatch h⟩
  | v :: l, h => by
    rw [List.mapM_cons]
    simp only [bind_assoc, pure_bind]
    refine (h v (.head _)).bind fun R hR => (mapM_pairs fun u hu => h u (.tail _ hu)).bind
      fun g ⟨e, hg⟩ => Good.pure ⟨by simp [e], fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hR
    · exact hg p hp

variable (χ w) in
/-- `F` is a function on the atoms `P` holds of, mapping each `a` to a
value related to `G a`: enumerated, its pairs are such (`V`); or kept
unevaluated over a set of atoms (enumerated, each once), its body is,
at each depth below `k`, `unknown` or a value `V` relates, and below
`j - 1` one `V'` relates. -/
def Fcn (j k : Nat) (V V' : D → Val → Prop) (F : Val) (P : Val → Prop) (G : Val → D) : Prop :=
  (∀ v, P v → v.atom) ∧
  ((∃ g, F = .fcn g ∧ (∀ v u, (v, u) ∈ g → P v ∧ V (G v) u) ∧ ∀ v, P v → ∃ u, (v, u) ∈ g) ∨
   (∃ S x e ρ σ, F = .lazy (.fcn S x e ρ σ) ∧ Atoms χ w j S P ∧ (∀ l, S = .set l → l.Nodup) ∧
     (∀ i < k, ∀ a, P a → Good ((tie (.classical χ) w i).ev σ ((x, .val a) :: ("$self", .val F) :: ρ) e) (V (G a))) ∧
     ∀ i < j - 1, ∀ a, P a → Good ((tie (.classical χ) w i).ev σ ((x, .val a) :: ("$self", .val F) :: ρ) e) (V' (G a))))

/-- `f[a]`, at each depth up to `k` and `j`, for `a` in its domain. -/
theorem Fcn.app {j k V V' F P G} (h : Fcn χ w j k V V' F P G) {i} (hi : i ≤ k) (hij : i ≤ j) {a} (ha : P a) :
    Good ((tie (.classical χ) w i).app F a) (V (G a)) := by
  cases i with
  | zero => exact Good.unknown
  | succ i =>
    show Good ((tie (.classical χ) w i).apply F a) _
    rcases h.2 with ⟨g, rfl, hg, hc⟩ | ⟨S, x, e, ρ, σ, rfl, hS, -, hbody, -⟩
    · unfold Ctx.apply
      obtain ⟨u, hu⟩ := hc a ha
      exact (lookupIn_good i (fun p hp => h.1 _ (hg p.1 p.2 hp).1) (List.mem_map.2 ⟨_, hu, rfl⟩)).imp
        fun R hR => (hg a R hR).2
    · unfold Ctx.apply
      refine (hS.mem (by omega) a).bind fun b hb => ?_
      cases b
      · exact absurd ha (by simpa using hb)
      · exact hbody i (by omega) a ha

/-- `force` enumerates a function kept unevaluated over an enumerated
set: still the same function. -/
theorem Fcn.force {j k V V' F P G} (h : Fcn χ w j k V V' F P G) {i} (hi : i ≤ k) (hij : i ≤ j) :
    Good ((tie (.classical χ) w i).force F) (Fcn χ w j k V V' · P G) := by
  rcases h.2 with ⟨g, rfl, -⟩ | ⟨S, x, e, ρ, σ, rfl, hS, hn, -⟩
  · exact Good.pure h
  · cases S with
    | set ks =>
      have hl := hS.2.2.2.1 ks rfl
      unfold Ctx.force
      refine (mapM_pairs (Φ := fun v R => V (G v) R) fun v hv => h.app hi hij ((hl v).1 hv)).bind
        fun g ⟨eg, hg⟩ => ?_
      refine (mkFcn_good i (fun p hp => h.1 _ ((hl _).1 (eg ▸ List.mem_map_of_mem hp)))
        (eg ▸ hn ks rfl)).imp fun R e' => ?_
      subst e'
      refine ⟨h.1, .inl ⟨g, rfl, fun v u hvu => ⟨(hl v).1 (eg ▸ List.mem_map_of_mem (f := Prod.fst) hvu),
        hg _ hvu⟩, fun v hv => ?_⟩⟩
      obtain ⟨q, hq, e''⟩ := List.mem_map.1 (show v ∈ g.map Prod.fst from eg ▸ (hl v).2 hv)
      exact ⟨q.2, e'' ▸ hq⟩
    | _ => exact Good.pure h

/-- An enumerated function's domain, the keys of its pairs. -/
theorem Fcn.keys {j k V V' g P G} (h : Fcn χ w j k V V' (.fcn g) P G) : ∀ v, v ∈ g.map Prod.fst ↔ P v := by
  rcases h.2 with ⟨_, e, hg, hc⟩ | ⟨_, _, _, _, _, e, -⟩ <;> cases e
  refine fun v => ⟨fun hv => ?_, fun hv => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv; exact (hg p.1 p.2 hp).1
  · obtain ⟨u, hu⟩ := hc v hv; exact List.mem_map.2 ⟨_, hu, rfl⟩

theorem Fcn.domain {j k V V' F P G} (h : Fcn χ w j k V V' F P G) : Good (Ctx.domain F) (Atoms χ w j · P) := by
  rcases h.2 with ⟨g, rfl, -⟩ | ⟨S, x, e, ρ, σ, rfl, hS, -, -⟩
  · exact Good.pure (atoms_set h.1 h.keys)
  · exact Good.pure hS

/-- The evaluator puts a value in order: still the same function, where
its values are so. -/
theorem Fcn.canon {j k V V' F P G} (hV : ∀ d u, V d u → V d u.canon) (h : Fcn χ w j k V V' F P G) :
    Fcn χ w j k V V' F.canon P G := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨g, rfl, hg, hc⟩ | ⟨S, x, e, ρ, σ, rfl, rest⟩
  · have hm : ∀ q, q ∈ g.attach.map (fun ⟨p, _⟩ => (p.1.canon, p.2.canon)) ↔
        ∃ p ∈ g, q = (p.1, p.2.canon) := fun q => by
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, by rw [canon_atom (h.1 _ (hg p.1 p.2 hp).1)]⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, by rw [canon_atom (h.1 _ (hg p.1 p.2 hp).1)]⟩
    refine .inl ⟨_, canon_fcn g, fun v u hvu => ?_, fun v hv => ?_⟩
    · obtain ⟨p, hp, e⟩ := (hm _).1 (mem_sortBy _ hvu)
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨(hg _ _ hp).1, hV _ _ (hg _ _ hp).2⟩
    · obtain ⟨u, hu⟩ := hc v hv
      obtain ⟨b, hb, e⟩ := sortBy_complete (·.1.code) ((hm (v, u.canon)).2 ⟨_, hu, rfl⟩)
      obtain ⟨p, hp, rfl⟩ := (hm b).1 (mem_sortBy _ hb)
      have := code_inj (ground_atom (h.1 _ (hg _ _ hp).1)) (ground_atom (h.1 v hv)) e
      exact ⟨p.2.canon, this ▸ hb⟩
  · have e' : (Val.lazy (.fcn S x e ρ σ)).canon = .lazy (.fcn S x e ρ σ) := by unfold Val.canon; rfl
    rw [e']
    exact .inr ⟨S, x, e, ρ, σ, rfl, rest⟩

/-- An enumerated function whose pairs are those of a table, each value
as its denotation. -/
theorem fcn_table {j k V V'} {l : List (Val × D)} {g : List (Val × Val)} (hn : (l.map Prod.fst).Nodup)
    (hk : ∀ p ∈ l, p.1.atom) (hg : ∀ k u, (k, u) ∈ g → ∃ d, (k, d) ∈ l ∧ V d u)
    (hc : ∀ p ∈ l, ∃ u, (p.1, u) ∈ g) : Fcn χ w j k V V' (.fcn g) (· ∈ l.map Prod.fst) (D.tableG l) := by
  refine ⟨fun v hv => ?_, .inl ⟨g, rfl, fun k u hku => ?_, fun v hv => ?_⟩⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv; exact hk p hp
  · obtain ⟨d, h1, h2⟩ := hg k u hku
    exact ⟨List.mem_map_of_mem (f := Prod.fst) h1, by rw [D.tableG_eq hn h1]; exact h2⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv; exact hc p hp

/-- An enumerated set of atoms the evaluator gives lists each once. -/
theorem nodup_atoms {l : List Val} (hc : Canon (.set l)) (ha : ∀ u ∈ l, u.atom) : l.Nodup := by
  cases hc with
  | set _ hp =>
    exact (strict (fun a h => ground_atom (ha a h)) hp).imp fun h e => by subst e; exact List.lt_irrefl _ h

theorem denFields_eq (δ) : ∀ fields : List (String × Expr),
    denFields δ fields = fields.map fun fe => (.str fe.1, den δ fe.2)
  | [] => rfl
  | (f, e) :: l => by simp [denFields, denFields_eq δ l]

/-- An operator of two integers, denoted. -/
theorem den_int {δ o a b m n} (ho : o ∈ D.intOps) (ha : den δ a = .atom (.int m))
    (hb : den δ b = .atom (.int n)) : den δ (.op o [a, b]) = D.arith o m n := by
  simp only [D.intOps, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [den, ha, hb, D.intOps]

theorem keys_atom {n k} (h : k ∈ keys n) : k.atom := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; rfl

theorem keys_nodup (n) : (keys n).Nodup :=
  nodup_map (fun a b e => by simp only [Val.int.injEq] at e; omega) List.nodup_range

theorem dens_eq (δ) : ∀ ts : List Expr, dens δ ts = ts.map (den δ)
  | [] => by simp [dens]
  | t :: ts => by simp [dens, dens_eq δ ts]

/-- `o` is TLA⁺'s, not a definition's. -/
def Builtin (w : World) (ρ : Env) (o : String) : Prop := ρ.lookup o = none ∧ w.defs.lookup o = none

theorem Builtin.lookup {ρ o} (h : Builtin w ρ o) (k) : (tie (.classical χ) w k).lookup ρ o = none := by
  unfold Ctx.lookup; rw [tie_w, h.1, h.2]; rfl

/-- What the evaluator binds an operator's parameter to: an operator for
`LAMBDA` or an operator's name, else the expression. -/
def argDef (w : World) (ρ : Env) : Expr → Def
  | .lambda ps e => .op ps e ρ
  | e@(.name g) => match ρ.lookup g <|> w.defs.lookup g with
    | some d@(.op (_ :: _) _ _) => d
    | _ => .expr e ρ
  | e => .expr e ρ

theorem arg_eq (c : Ctx) {w} (hw : c.w = w) (ρ a) : c.arg ρ a = argDef w ρ a := by
  subst hw; cases a <;> rfl

/-! ## The fragment -/

variable (χ w) in
/-- An enumerated set of sets of atoms, those whose predicate `Q` holds
of: each element is a set of atoms some predicate of `Q` fits, and each
predicate of `Q` fits one. -/
def SetsOf (N : Nat) (l : List Val) (Q : (Val → Prop) → Prop) : Prop :=
  (∀ u ∈ l, ∃ P, Atoms χ w N u P ∧ Q P) ∧ ∀ P, Q P → ∃ u ∈ l, Atoms χ w N u P

/-- `sortBy` keeps each value of key `[6]`. -/
theorem nub_six {α : Type} : ∀ {l : List (List Int × α)} {a}, a ∈ l → a.1 = [6] → a ∈ sortBy.nub l
  | [], _, h, _ => by cases h
  | b :: l, a, h, ha => by
    rw [sortBy.nub]
    by_cases e : a = b
    · subst e; exact .head _
    · refine .tail _ (nub_six (mem_dropWhile ?_ ((List.mem_cons.1 h).resolve_left e)) ha)
      rw [ha]
      by_cases hb : b.1 = [6]
      · simp [hb]
      · simp [hb, Ne.symm hb]
termination_by l => l.length
decreasing_by simp_wf; exact Nat.lt_succ_of_le ((List.dropWhile_suffix _).length_le)

theorem mem_sortBy_six {α : Type} (k : α → List Int) {l : List α} {a} (h : a ∈ l) (ha : k a = [6]) :
    a ∈ sortBy k l := by
  have : (k a, a) ∈ (l.map fun a => (k a, a)).mergeSort fun p q => decide (p.1 ≤ q.1) :=
    (List.mergeSort_perm _ _).mem_iff.2 (List.mem_map.2 ⟨a, h, rfl⟩)
  exact List.mem_map.2 ⟨_, nub_six this ha, rfl⟩

/-- The evaluator puts a set of sets in order: still the same. -/
theorem SetsOf.canon {N l Q} (h : SetsOf χ w N l Q) :
    SetsOf χ w N (sortBy Val.code (l.attach.map fun ⟨a, _⟩ => a.canon)) Q := by
  have hm : ∀ v, v ∈ l.attach.map (fun ⟨a, _⟩ => a.canon) ↔ ∃ a ∈ l, v = a.canon := fun v => by
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩⟩
  refine ⟨fun u hu => ?_, fun P hP => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (hm u).1 (mem_sortBy _ hu)
    obtain ⟨P, hA, hP⟩ := h.1 a ha
    exact ⟨P, hA.canon, hP⟩
  · obtain ⟨a, ha, hA⟩ := h.2 P hP
    have hc : a.canon ∈ l.attach.map (fun ⟨a, _⟩ => a.canon) := (hm _).2 ⟨a, ha, rfl⟩
    by_cases hg : a.canon.ground
    · obtain ⟨b, hb, e⟩ := sortBy_complete Val.code hc
      have gb : b.ground := by
        refine Classical.byContradiction fun ng => ?_
        have h6 : b.code = [6] := by simp [Val.code, ng]
        have := code_lt_six hg
        rw [← e, h6] at this
        exact List.lt_irrefl _ this
      exact ⟨b, hb, code_inj gb hg e ▸ hA.canon⟩
    · exact ⟨_, mem_sortBy_six _ hc (by simp [Val.code, hg]), hA.canon⟩

theorem SetsOf.mono {N N' l Q} (h : SetsOf χ w N l Q) (hN : N' ≤ N) : SetsOf χ w N' l Q :=
  ⟨fun u hu => let ⟨P, hA, hP⟩ := h.1 u hu; ⟨P, hA.mono hN, hP⟩,
   fun P hP => let ⟨u, hu, hA⟩ := h.2 P hP; ⟨u, hu, hA.mono hN⟩⟩

/-- The kinds of the fragment's expressions. -/
inductive Kind | atom | set | bool | fcn (κ : Kind) | sets

/-- The kind `n` functions down. -/
def Kind.at : Kind → Nat → Kind
  | .fcn κ, n + 1 => κ.at n
  | κ, _ => κ

theorem Kind.at_zero (κ : Kind) : κ.at 0 = κ := by cases κ <;> rfl

/-- There are `n` functions down. -/
def Kind.deep : Kind → Nat → Prop
  | _, 0 => True
  | .fcn κ, n + 1 => κ.deep n
  | _, _ + 1 => False

/-- A kind whose claims do not depend on the depth observed: all but
functions. -/
def Kind.plain : Kind → Prop
  | .fcn _ => False
  | _ => True

/-- `(j', k')` is below `(j, k)`: the same level and no deeper, or a lower
level and no deeper than it. -/
def Below (j' k' j k : Nat) : Prop := (j' = j ∧ k' ≤ k) ∨ (j' < j ∧ k' ≤ j')

theorem Below.refl (j k : Nat) : Below j k j k := .inl ⟨rfl, Nat.le_refl _⟩

theorem Below.diag {a b : Nat} (h : a ≤ b) : Below a a b b := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact .inr ⟨h, Nat.le_refl _⟩
  · exact .inl ⟨rfl, Nat.le_refl _⟩

theorem Below.trans {a b c d e f : Nat} (h : Below a b c d) (h' : Below c d e f) : Below a b e f := by
  unfold Below at *; omega

/-- One level down, no deeper than it. -/
theorem Below.down (j k : Nat) (hj : 0 < j) : Below (j - 1) (j - 1) j k := .inr ⟨by omega, Nat.le_refl _⟩

theorem Below.level {j' k' j k} (h : Below j' k' j k) : j' ≤ j := by unfold Below at h; omega

variable (χ w) in
/-- A value as a denotation of a kind says, at level `j` for what an
evaluation of depth up to `k` observes of it and at level `j - 1` for
the rest: an atom; a set of atoms (`Atoms j`); a Boolean; a function
from atoms to values of a kind, its values as claimed at `(j, k)`, and
below `j - 1` at `(j - 1, j - 1)`; or a set of sets of atoms. -/
def Fits : Nat → Nat → Kind → D → Val → Prop
  | _, _, .atom, d, R => R.atom ∧ d = .atom R
  | j, _, .set, d, R => ∃ P, d = .set P ∧ Atoms χ w j R P
  | _, _, .bool, d, R => ∃ b, R = .bool b ∧ (b = true ↔ d.holds) ∧ ∃ p, d = .prop p
  | j, k, .fcn κ, d, R => ∃ P G, d = .fcn P G ∧ Fcn χ w j k (Fits j k κ) (Fits (j - 1) (j - 1) κ) R P G
  | j, _, .sets, d, R => ∃ Q, d = .sets Q ∧ ∃ l, R = .set l ∧ SetsOf χ w j l Q

theorem Fits.canon {j k} : ∀ {κ d R}, Fits χ w j k κ d R → Fits χ w j k κ d R.canon
  | .atom, _, _, h => by rw [canon_atom h.1]; exact h
  | .set, _, _, ⟨P, d, hR⟩ => ⟨P, d, hR.canon⟩
  | .bool, _, _, ⟨b, e, hb⟩ => ⟨b, by rw [e]; unfold Val.canon; rfl, hb⟩
  | .fcn _, _, _, ⟨P, G, d, hR⟩ => ⟨P, G, d, hR.canon fun _ _ h => Fits.canon h⟩
  | .sets, _, _, ⟨Q, d, l, e, hl⟩ => ⟨Q, d, _, by rw [e, canon_set], hl.canon⟩

theorem Fits.mono : ∀ {κ j k j' k' d R}, Below j' k' j k → Fits χ w j k κ d R → Fits χ w j' k' κ d R
  | .atom, _, _, _, _, _, _, _, h => h
  | .bool, _, _, _, _, _, _, _, h => h
  | .set, _, _, _, _, _, _, hb, ⟨P, d, hR⟩ => ⟨P, d, hR.mono hb.level⟩
  | .sets, _, _, _, _, _, _, hb, ⟨Q, d, l, e, hl⟩ => ⟨Q, d, l, e, hl.mono hb.level⟩
  | .fcn κ, j, k, j', k', _, _, hb, ⟨P, G, d, ha, hF⟩ => by
    refine ⟨P, G, d, ha, ?_⟩
    rcases hF with ⟨g, e, hg, hc⟩ | ⟨S, x, b, ρ, σ, e, hS, hl, hsh, hdp⟩
    · exact .inl ⟨g, e, fun v u h => ⟨(hg v u h).1, Fits.mono hb (hg v u h).2⟩, hc⟩
    rcases hb with ⟨rfl, hk⟩ | ⟨hj, hk⟩
    · exact .inr ⟨S, x, b, ρ, σ, e, hS, hl, fun i hi a ha' =>
        (hsh i (by omega) a ha').imp fun _ h => Fits.mono (.inl ⟨rfl, hk⟩) h, hdp⟩
    · refine .inr ⟨S, x, b, ρ, σ, e, hS.mono (by omega), hl, fun i hi a ha' => ?_, fun i hi a ha' => ?_⟩
      · exact (hdp i (by omega) a ha').imp fun _ h => Fits.mono (by unfold Below; omega) h
      · exact (hdp i (by omega) a ha').imp fun _ h => Fits.mono (Below.diag (by omega)) h

/-- A plain kind claims the same at every depth observed. -/
theorem Fits.plain {κ j k k' d R} (hκ : κ.plain) (h : Fits χ w j k κ d R) : Fits χ w j k' κ d R := by
  cases κ with
  | fcn _ => exact hκ.elim
  | _ => exact h

/-- An atom or a Boolean is so at every level. -/
theorem Fits.flat {κ j k j' k' d R} (hκ : κ = .atom ∨ κ = .bool) (h : Fits χ w j k κ d R) :
    Fits χ w j' k' κ d R := by
  rcases hκ with rfl | rfl <;> exact h

variable (χ w) in
/-- The fragment, by kind (the module's docstring lists it): names
defined, `LET` and operators applied, of any kind; atoms; sets of atoms;
functions from atoms; and Booleans. -/
inductive Frag : Nat → Nat → Env → DEnv → Kind → Expr → Prop
  | int {j k ρ δ} n : Frag j k ρ δ .atom (.int n)
  | str {j k ρ δ} s : Frag j k ρ δ .atom (.str s)
  | bool {j k ρ δ} b : Frag j k ρ δ .atom (.bool b)
  | val {j k ρ δ x V κ} : ρ.lookup x = some (.val V) → Fits χ w j k κ (δ.val x) V → Frag j k ρ δ κ (.name x)
  | defn {j k ρ δ x d ρ' δ' κ} : (ρ.lookup x <|> w.defs.lookup x) = some (.expr d ρ') →
      Frag j k ρ' δ' κ d → δ.val x = den δ' d → Frag j k ρ δ κ (.name x)
  | letIn {j k ρ δ x d body κ} : Frag j k ((x, .expr d ρ) :: ρ) (δ.bind x (den δ d)) κ body →
      Frag j k ρ δ κ (.letIn x [] d body)
  | call {j k ρ δ o args ps body ρ' δ' κ} : (ρ.lookup o <|> w.defs.lookup o) = some (.op ps body ρ') →
      ps.length = args.length →
      Frag j k (ps.zip (args.map (argDef w ρ)) ++ ρ') δ' κ body → den δ (.op o args) = den δ' body →
      Frag j k ρ δ κ (.op o args)
  | letOp {j k ρ δ f ps d body κ} : ps ≠ [] →
      Frag j k ((f, .op ps d ρ) :: ρ) (δ.bindOp f fun ds => den (δ.binds (ps.zip ds)) d) κ body →
      Frag j k ρ δ κ (.letIn f ps d body)
  | lit {j k ρ δ ts} : Builtin w ρ "{}" → (∀ t ∈ ts, Frag j k ρ δ .atom t) → Frag j k ρ δ .set (.op "{}" ts)
  | cup {j k ρ δ a b} : Builtin w ρ "\\cup" → Frag j k ρ δ .set a → Frag j k ρ δ .set b →
      Frag j k ρ δ .set (.op "\\cup" [a, b])
  | cap {j k ρ δ a b} : Builtin w ρ "\\cap" → Frag j k ρ δ .set a → Frag j k ρ δ .set b →
      Frag j k ρ δ .set (.op "\\cap" [a, b])
  | diff {j k ρ δ a b} : Builtin w ρ "\\" → Frag j k ρ δ .set a → Frag j k ρ δ .set b →
      Frag j k ρ δ .set (.op "\\" [a, b])
  | filter {j k ρ δ x s p} : Frag j k ρ δ .set s →
      (∀ v, (den δ s).mem v → Frag j k ((x, .val v) :: ρ) (δ.bind x (.atom v)) .bool p) →
      Frag j k ρ δ .set (.bind .filter x s p)
  | map {j k ρ δ x s e} : Frag j k ρ δ .set s →
      (∀ v, (den δ s).mem v → Frag j k ((x, .val v) :: ρ) (δ.bind x (.atom v)) .atom e) →
      Frag j k ρ δ .set (.bind .map x s e)
  | eq {j k ρ δ a b κ} : Builtin w ρ "=" → Frag j k ρ δ κ a → Frag j k ρ δ κ b → Frag j k ρ δ .bool (.op "=" [a, b])
  | mem {j k ρ δ a b} : Builtin w ρ "\\in" → Frag j k ρ δ .atom a → Frag j k ρ δ .set b →
      Frag j k ρ δ .bool (.op "\\in" [a, b])
  | sub {j k ρ δ a b} : Builtin w ρ "\\subseteq" → Frag j k ρ δ .set a → Frag j k ρ δ .set b →
      Frag j k ρ δ .bool (.op "\\subseteq" [a, b])
  | and {j k ρ δ p q} : Builtin w ρ "/\\" → Frag j k ρ δ .bool p → Frag j k ρ δ .bool q →
      Frag j k ρ δ .bool (.op "/\\" [p, q])
  | or {j k ρ δ p q} : Builtin w ρ "\\/" → Frag j k ρ δ .bool p → Frag j k ρ δ .bool q →
      Frag j k ρ δ .bool (.op "\\/" [p, q])
  | not {j k ρ δ p} : Builtin w ρ "~" → Frag j k ρ δ .bool p → Frag j k ρ δ .bool (.op "~" [p])
  | fcn {j k ρ δ x s e κ} : Frag j k ρ δ .set s →
      (∀ v, (den δ s).mem v → ∀ ρ', (∀ y, y ≠ "$self" → ρ'.lookup y = ((x, .val v) :: ρ).lookup y) →
        Frag j k ρ' (δ.bind x (.atom v)) κ e) →
      Frag j k ρ δ (.fcn κ) (.bind .fcn x s e)
  | app {j k ρ δ f a κ} : Builtin w ρ "app" → Frag j k ρ δ (.fcn κ) f → Frag j k ρ δ .atom a →
      (∃ u, den δ a = .atom u ∧ (den δ (.op "DOMAIN" [f])).mem u) → Frag j k ρ δ κ (.op "app" [f, a])
  | domain {j k ρ δ f κ} : Builtin w ρ "DOMAIN" → Frag j k ρ δ (.fcn κ) f → Frag j k ρ δ .set (.op "DOMAIN" [f])
  | tuple {j k ρ δ ts κ} : Builtin w ρ "<<>>" → (∀ t ∈ ts, Frag j k ρ δ κ t) → Frag j k ρ δ (.fcn κ) (.op "<<>>" ts)
  | record {j k ρ δ fields κ} : (fields.map Prod.fst).Nodup → (∀ p ∈ fields, Frag j k ρ δ κ p.2) →
      Frag j k ρ δ (.fcn κ) (.record fields)
  | ite {j k ρ δ p a b κ} : Builtin w ρ "IF" → Frag j k ρ δ .bool p →
      ((den δ p).holds → Frag j k ρ δ κ a) → (¬ (den δ p).holds → Frag j k ρ δ κ b) →
      Frag j k ρ δ κ (.op "IF" [p, a, b])
  | recfcn {j k ρ δ x s e κ} : Frag j k ρ δ .set s → κ.plain →
      (∃ G : Val → D, ∀ v, (den δ s).mem v →
        G v = den ((δ.bind "$self" (.fcn (fun v => (den δ s).mem v) G)).bind x (.atom v)) e) →
      (∀ j' k', Below j' k' j k → ∀ F v, Fits χ w j' k' (.fcn κ) (den δ (.bind .recfcn x s e)) F → (den δ s).mem v →
        Frag j' k' ((x, .val v) :: ("$self", .val F) :: ρ)
          ((δ.bind "$self" (den δ (.bind .recfcn x s e))).bind x (.atom v)) κ e) →
      Frag j k ρ δ (.fcn κ) (.bind .recfcn x s e)
  | choose {j k ρ δ x s p} : Chooses χ → δ.choose = χ → Frag j k ρ δ .set s →
      (∀ v, (den δ s).mem v → Frag j k ((x, .val v) :: ρ) (δ.bind x (.atom v)) .bool p) →
      (∃ v, (den δ s).mem v ∧ (den (δ.bind x (.atom v)) p).holds) →
      Frag j k ρ δ .atom (.bind .choose x s p)
  | chooseSets {j k ρ δ x s p} : Chooses χ → δ.choose = χ → Frag j k ρ δ .sets s →
      (∀ j' k', Below j' k' j k → ∀ P u, (den δ s).memSet P → Atoms χ w j' u P →
        Frag j' k' ((x, .val u) :: ρ) (δ.bind x (.set P)) .bool p) →
      (∃ P, (den δ s).memSet P ∧ (den (δ.bind x (.set P)) p).holds) →
      (∀ P, (den δ s).memSet P → ∃ v, Enum v P) →
      Frag j k ρ δ .set (.bind .choose x s p)
  | litSets {j k ρ δ ts} : Builtin w ρ "{}" → ts ≠ [] → (∀ t ∈ ts, Frag j k ρ δ .set t) →
      Frag j k ρ δ .sets (.op "{}" ts)
  | cupSets {j k ρ δ a b} : Builtin w ρ "\\cup" → Frag j k ρ δ .sets a → Frag j k ρ δ .sets b →
      Frag j k ρ δ .sets (.op "\\cup" [a, b])
  | capSets {j k ρ δ a b} : Builtin w ρ "\\cap" → Frag j k ρ δ .sets a → Frag j k ρ δ .sets b →
      Frag j k ρ δ .sets (.op "\\cap" [a, b])
  | diffSets {j k ρ δ a b} : Builtin w ρ "\\" → Frag j k ρ δ .sets a → Frag j k ρ δ .sets b →
      Frag j k ρ δ .sets (.op "\\" [a, b])
  | filterSets {j k ρ δ x s p} : Frag j k ρ δ .sets s →
      (∀ j' k', Below j' k' j k → ∀ P u, (den δ s).memSet P → Atoms χ w j' u P →
        Frag j' k' ((x, .val u) :: ρ) (δ.bind x (.set P)) .bool p) →
      Frag j k ρ δ .sets (.bind .filter x s p)
  | mapSets {j k ρ δ x s e} : Frag j k ρ δ .set s → (∃ u, (den δ s).mem u) →
      (∀ v, (den δ s).mem v → Frag j k ((x, .val v) :: ρ) (δ.bind x (.atom v)) .set e) →
      Frag j k ρ δ .sets (.bind .map x s e)
  | memSets {j k ρ δ a b} : Builtin w ρ "\\in" → Frag j k ρ δ .set a → Frag j k ρ δ .sets b →
      Frag j k ρ δ .bool (.op "\\in" [a, b])
  | allSets {j k ρ δ x s p} : Frag j k ρ δ .sets s →
      (∀ j' k', Below j' k' j k → ∀ P u, (den δ s).memSet P → Atoms χ w j' u P →
        Frag j' k' ((x, .val u) :: ρ) (δ.bind x (.set P)) .bool p) →
      Frag j k ρ δ .bool (.bind .all x s p)
  | exSets {j k ρ δ x s p} : Frag j k ρ δ .sets s →
      (∀ j' k', Below j' k' j k → ∀ P u, (den δ s).memSet P → Atoms χ w j' u P →
        Frag j' k' ((x, .val u) :: ρ) (δ.bind x (.set P)) .bool p) →
      Frag j k ρ δ .bool (.bind .ex x s p)
  | except {j k ρ δ f us κ} : Frag j k ρ δ (.fcn κ) f → (∀ u ∈ us, ∀ t ∈ u.1, Frag j k ρ δ .atom t) →
      (∀ u ∈ us, (Kind.fcn κ).deep u.1.length) →
      (∀ u ∈ us, ∀ j' k', Below j' k' j k → ∀ v d, Fits χ w j' k' ((Kind.fcn κ).at u.1.length) d v →
        Frag j' k' (("@", .val v) :: ρ) (δ.bind "@" d) ((Kind.fcn κ).at u.1.length) u.2) →
      Frag j k ρ δ (.fcn κ) (.except f us)
  | arith {j k ρ δ o a b} : Builtin w ρ o → o ∈ ["+", "-", "*", "\\div", "%", "^"] →
      Frag j k ρ δ .atom a → Frag j k ρ δ .atom b → (∃ v, den δ (.op o [a, b]) = .atom v) →
      Frag j k ρ δ .atom (.op o [a, b])
  | neg {j k ρ δ a} : Builtin w ρ "-." → Frag j k ρ δ .atom a → (∃ v, den δ (.op "-." [a]) = .atom v) →
      Frag j k ρ δ .atom (.op "-." [a])
  | less {j k ρ δ o a b} : Builtin w ρ o → o ∈ ["<", "<=", ">", ">="] → Frag j k ρ δ .atom a → Frag j k ρ δ .atom b →
      (∃ m, den δ a = .atom (.int m)) → (∃ n, den δ b = .atom (.int n)) → Frag j k ρ δ .bool (.op o [a, b])
  | range {j k ρ δ a b} : Builtin w ρ ".." → Frag j k ρ δ .atom a → Frag j k ρ δ .atom b →
      (∃ m, den δ a = .atom (.int m)) → (∃ n, den δ b = .atom (.int n)) → Frag j k ρ δ .set (.op ".." [a, b])
  | all {j k ρ δ x s p} : Frag j k ρ δ .set s →
      (∀ v, (den δ s).mem v → Frag j k ((x, .val v) :: ρ) (δ.bind x (.atom v)) .bool p) →
      Frag j k ρ δ .bool (.bind .all x s p)
  | ex {j k ρ δ x s p} : Frag j k ρ δ .set s →
      (∀ v, (den δ s).mem v → Frag j k ((x, .val v) :: ρ) (δ.bind x (.atom v)) .bool p) →
      Frag j k ρ δ .bool (.bind .ex x s p)

/-- The fragment at a lower level and depth. -/
theorem Frag.mono {j k ρ δ κ e} (h : Frag χ w j k ρ δ κ e) : ∀ {j' k'}, Below j' k' j k → Frag χ w j' k' ρ δ κ e := by
  induction h with
  | int n => exact fun _ => .int n
  | str n => exact fun _ => .str n
  | bool n => exact fun _ => .bool n
  | val hx hV => exact fun hb => .val hx (hV.mono hb)
  | defn hx _ hd ih => exact fun hb => .defn hx (ih hb) hd
  | letIn _ ih => exact fun hb => .letIn (ih hb)
  | call hx hn _ hd ih => exact fun hb => .call hx hn (ih hb) hd
  | letOp hp _ ih => exact fun hb => .letOp hp (ih hb)
  | lit hl _ ih => exact fun hb => .lit hl fun t ht => ih t ht hb
  | cup hl _ _ iha ihb => exact fun hb => .cup hl (iha hb) (ihb hb)
  | cap hl _ _ iha ihb => exact fun hb => .cap hl (iha hb) (ihb hb)
  | diff hl _ _ iha ihb => exact fun hb => .diff hl (iha hb) (ihb hb)
  | filter _ _ ihs ihp => exact fun hb => .filter (ihs hb) fun v hv => ihp v hv hb
  | map _ _ ihs ihe => exact fun hb => .map (ihs hb) fun v hv => ihe v hv hb
  | eq hl _ _ iha ihb => exact fun hb => .eq hl (iha hb) (ihb hb)
  | mem hl _ _ iha ihb => exact fun hb => .mem hl (iha hb) (ihb hb)
  | sub hl _ _ iha ihb => exact fun hb => .sub hl (iha hb) (ihb hb)
  | and hl _ _ iha ihb => exact fun hb => .and hl (iha hb) (ihb hb)
  | or hl _ _ iha ihb => exact fun hb => .or hl (iha hb) (ihb hb)
  | not hl _ ih => exact fun hb => .not hl (ih hb)
  | fcn _ _ ihs ihe => exact fun hb => .fcn (ihs hb) fun v hv ρ' hρ => ihe v hv ρ' hρ hb
  | app hl _ _ hd ihf iha => exact fun hb => .app hl (ihf hb) (iha hb) hd
  | domain hl _ ih => exact fun hb => .domain hl (ih hb)
  | tuple hl _ ih => exact fun hb => .tuple hl fun t ht => ih t ht hb
  | record hn _ ih => exact fun hb => .record hn fun p hp => ih p hp hb
  | ite hl _ _ _ ihp iha ihb => exact fun hb => .ite hl (ihp hb) (fun h => iha h hb) fun h => ihb h hb
  | recfcn _ hκ hG he ihs _ => exact fun hb => .recfcn (ihs hb) hκ hG fun j' k' hb' => he j' k' (hb'.trans hb)
  | choose hχ hδ _ _ hex ihs ihp => exact fun hb => .choose hχ hδ (ihs hb) (fun v hv => ihp v hv hb) hex
  | chooseSets hχ hδ _ hp hex hfin ihs _ =>
    exact fun hb => .chooseSets hχ hδ (ihs hb) (fun j' k' hb' => hp j' k' (hb'.trans hb)) hex hfin
  | litSets hl hne _ ih => exact fun hb => .litSets hl hne fun t ht => ih t ht hb
  | cupSets hl _ _ iha ihb => exact fun hb => .cupSets hl (iha hb) (ihb hb)
  | capSets hl _ _ iha ihb => exact fun hb => .capSets hl (iha hb) (ihb hb)
  | diffSets hl _ _ iha ihb => exact fun hb => .diffSets hl (iha hb) (ihb hb)
  | filterSets _ hp ihs _ => exact fun hb => .filterSets (ihs hb) fun j' k' hb' => hp j' k' (hb'.trans hb)
  | mapSets _ hne _ ihs ihe => exact fun hb => .mapSets (ihs hb) hne fun v hv => ihe v hv hb
  | memSets hl _ _ iha ihb => exact fun hb => .memSets hl (iha hb) (ihb hb)
  | allSets _ hp ihs _ => exact fun hb => .allSets (ihs hb) fun j' k' hb' => hp j' k' (hb'.trans hb)
  | exSets _ hp ihs _ => exact fun hb => .exSets (ihs hb) fun j' k' hb' => hp j' k' (hb'.trans hb)
  | except _ _ hd he ihf ihk _ =>
    exact fun hb => .except (ihf hb) (fun u hu t ht => ihk u hu t ht hb) hd
      fun u hu j' k' hb' => he u hu j' k' (hb'.trans hb)
  | arith hl ho _ _ hv iha ihb => exact fun hb => .arith hl ho (iha hb) (ihb hb) hv
  | neg hl _ hv ih => exact fun hb => .neg hl (ih hb) hv
  | less hl ho _ _ ha hb' iha ihb => exact fun hb => .less hl ho (iha hb) (ihb hb) ha hb'
  | range hl _ _ ha hb' iha ihb => exact fun hb => .range hl (iha hb) (ihb hb) ha hb'
  | all _ _ ihs ihp => exact fun hb => .all (ihs hb) fun v hv => ihp v hv hb
  | ex _ _ ihs ihp => exact fun hb => .ex (ihs hb) fun v hv => ihp v hv hb

variable (χ w) in
/-- A value of an expression of the fragment, as its denotation says. -/
def Holds (j k : Nat) (δ : DEnv) (κ : Kind) (e : Expr) (R : Val) : Prop := Fits χ w j k κ (den δ e) R

theorem Holds.congr {j k δ δ' κ e e' R} (h : den δ e = den δ' e') :
    Holds χ w j k δ κ e R ↔ Holds χ w j k δ' κ e' R := by
  simp only [Holds, h]

theorem Holds.canon {j k δ κ e R} (h : Holds χ w j k δ κ e R) : Holds χ w j k δ κ e R.canon := Fits.canon h

/-- An evaluation one level down, as the evaluator's at each depth. -/
theorem sem_good {j k ρ δ κ e}
    (h : ∀ n < k, ∀ σ, Good ((tie (.classical χ) w n).eval σ ρ e) (Holds χ w j k δ κ e)) :
    ∀ n ≤ k, ∀ σ, Good (sem (.classical χ) w n σ ρ e) (Holds χ w j k δ κ e)
  | 0, _, _ => Good.unknown
  | n + 1, hn, σ => (h n hn σ).map fun _ hR => hR.canon

end

section
variable {χ : (Val → Prop) → Val} {w : World}

theorem mapM_pure {f : Val → M Val} : ∀ {vs : List Val}, (∀ v ∈ vs, f v = pure v) → vs.mapM f = pure vs
  | [], _ => rfl
  | v :: vs, h => by
    rw [List.mapM_cons, h v (.head _), mapM_pure fun u hu => h u (.tail _ hu)]; rfl

/-- `force` of each of a list of values, each kept as it is related. -/
theorem mapM_force {f : Val → M Val} {Φ : Expr → Val → Prop} (hf : ∀ a A, Φ a A → Good (f A) (Φ a)) :
    ∀ {args : List Expr} {vs : List Val}, Zip Φ args vs → Good (vs.mapM f) (Zip Φ args)
  | [], [], _ => Good.pure ⟨rfl, fun _ h => nomatch h⟩
  | a :: args, A :: vs, ⟨hl, hz⟩ => by
    rw [List.mapM_cons]
    refine (hf a A (hz (a, A) (.head _))).bind fun B hB =>
      (mapM_force hf ⟨by simpa using hl, fun p hp => hz p (.tail _ hp)⟩).bind fun bs hbs => ?_
    exact Good.pure ⟨by simp [hbs.1], fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hB
      · exact hbs.2 p hp⟩
  | [], _ :: _, ⟨hl, _⟩ | _ :: _, [], ⟨hl, _⟩ => by simp at hl

/-- The arguments of a built-in operator, evaluated one by one, then its
values. -/
theorem strictOp_good {σ ρ o args n} (hap : o ≠ "app") {Φ : Expr → Val → Prop} {Ψ : Val → Prop}
    (ha : ∀ a ∈ args, Good (sem (.classical χ) w n σ ρ a) (Φ a))
    (hp : ∀ a A, Φ a A → Good ((tie (.classical χ) w n).force A) (Φ a))
    (hs : ∀ vs, Zip Φ args vs → Good ((tie (.classical χ) w n).strict o vs) Ψ) :
    Good (Ctx.op.strictOp (tie (.classical χ) w n) σ ρ o args) Ψ := by
  unfold Ctx.op.strictOp
  have : (o == "app") = false := by simpa using hap
  simp only [this]
  exact (mapM_good ha).bind fun vs hz => (mapM_force hp hz).bind hs

/-- `strictOp` of two arguments. -/
theorem strictOp2_good {σ ρ o a b n} (hap : o ≠ "app") {Φa Φb Ψ : Val → Prop}
    (ha : Good (sem (.classical χ) w n σ ρ a) Φa) (hb : Good (sem (.classical χ) w n σ ρ b) Φb)
    (pa : ∀ A, Φa A → Good ((tie (.classical χ) w n).force A) Φa)
    (pb : ∀ B, Φb B → Good ((tie (.classical χ) w n).force B) Φb)
    (hs : ∀ A B, Φa A → Φb B → Good ((tie (.classical χ) w n).strict o [A, B]) Ψ) :
    Good (Ctx.op.strictOp (tie (.classical χ) w n) σ ρ o [a, b]) Ψ := by
  unfold Ctx.op.strictOp
  have : (o == "app") = false := by simpa using hap
  have two : ∀ {f : Expr → M Val}, [a, b].mapM f = (do let A ← f a; let B ← f b; pure [A, B]) := by
    intro f; simp [List.mapM_cons]
  simp only [this, two, bind_assoc]
  refine ha.bind fun A hA => hb.bind fun B hB => ?_
  simp only [pure_bind, Bool.false_eq_true, ite_false, List.mapM_cons, List.mapM_nil, bind_assoc]
  exact (pa A hA).bind fun A' hA' => (pb B hB).bind fun B' hB' => hs A' B' hA' hB'

/-- `strictOp` of one argument. -/
theorem strictOp1_good {σ ρ o a n} (hap : o ≠ "app") {Φ Ψ : Val → Prop}
    (ha : Good (sem (.classical χ) w n σ ρ a) Φ) (pa : ∀ A, Φ A → Good ((tie (.classical χ) w n).force A) Φ)
    (hs : ∀ A, Φ A → Good ((tie (.classical χ) w n).strict o [A]) Ψ) :
    Good (Ctx.op.strictOp (tie (.classical χ) w n) σ ρ o [a]) Ψ := by
  unfold Ctx.op.strictOp
  have : (o == "app") = false := by simpa using hap
  have one : ∀ {f : Expr → M Val}, [a].mapM f = (do let A ← f a; pure [A]) := by
    intro f; simp [List.mapM_cons]
  simp only [this, one, bind_assoc]
  refine ha.bind fun A hA => ?_
  simp only [pure_bind, Bool.false_eq_true, ite_false, List.mapM_cons, List.mapM_nil, bind_assoc]
  exact (pa A hA).bind fun A' hA' => hs A' hA'

theorem strict_two (c : Ctx) {o A B} (h1 : o ≠ "{}") (h2 : o ≠ "<<>>") (h3 : o ≠ "\\X") :
    c.strict o [A, B] = c.strict2 o A B := by
  unfold Ctx.strict; split <;> simp_all

theorem strict2_arith (c : Ctx) {o f} (ho : o ∈ D.intOps)
    (hf : Ctx.arith o = some f) (m n : Int) : c.strict2 o (.int m) (.int n) = f m n := by
  simp only [D.intOps, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [Ctx.arith, Option.some.injEq] at hf; subst hf; rfl

theorem strict_one (c : Ctx) {o A} (h1 : o ≠ "{}") (h2 : o ≠ "<<>>") (h3 : o ≠ "\\X") :
    c.strict o [A] = c.strict1 o A := by
  unfold Ctx.strict; split <;> simp_all

theorem op_call (c : Ctx) {σ ρ o args ps body ρ'} (hl : c.lookup ρ o = some (.op ps body ρ')) :
    c.op σ ρ o args = if ps.length != args.length then undef s!"{o} applied to {args.length} arguments"
      else c.ev σ (ps.zip (args.map (c.arg ρ)) ++ ρ') body := by
  unfold Ctx.op; rw [hl]

theorem op_if (c : Ctx) {σ ρ p a b} (hl : c.lookup ρ "IF" = none) :
    c.op σ ρ "IF" [p, a, b] = (do c.ev σ ρ (if ← (c.ev σ ρ p >>= asBool) then a else b)) := by
  unfold Ctx.op; rw [hl]; simp

theorem op_eq_same (c : Ctx) {σ ρ a b} (hl : c.lookup ρ "=" = none) :
    c.op σ ρ "=" [a, b] = if a.same b then pure (.bool true) else Ctx.op.strictOp c σ ρ "=" [a, b] := by
  unfold Ctx.op; rw [hl]; simp

theorem eq_set_good (k) (hk : k ≤ N) {S T P Q} (hS : Atoms χ w N S P) (hT : Atoms χ w N T Q) :
    Good ((tie (.classical χ) w k).eq S T) (· = true ↔ ∀ v, P v ↔ Q v) := by
  cases k with
  | zero => exact Good.unknown
  | succ i => rw [tie_eq]; exact equal_good i (by omega) hS hT

/-- `force` keeps a value as its denotation says. -/
theorem Fits.force {j k i} (hi : i ≤ k) (hij : i ≤ j) : ∀ {κ d R}, Fits χ w j k κ d R →
    Good ((tie (.classical χ) w i).force R) (Fits χ w j k κ d)
  | .atom, _, _, h => by rw [force_pure _ (.inl h.1)]; exact Good.pure h
  | .set, _, _, h@⟨_, _, hR⟩ => by rw [force_pure _ (.inr hR.isSet)]; exact Good.pure h
  | .bool, _, _, h@⟨_, e, _⟩ => by rw [force_pure _ (.inl (by rw [e]; rfl))]; exact Good.pure h
  | .fcn _, _, _, ⟨P, G, d, h⟩ => (h.force hi hij).imp fun _ h' => ⟨P, G, d, h'⟩
  | .sets, _, _, h@⟨_, _, _, e, _⟩ => by rw [force_pure _ (.inr (by rw [e]; rfl))]; exact Good.pure h

/-- Enumerating a list of sets of atoms: each kept is one of them, and a
predicate fitting one fits one kept. -/
theorem mkSet_sets_good (k) (hk : k ≤ N) {vs : List Val} (hv : ∀ u ∈ vs, ∃ P, Atoms χ w N u P) :
    Good ((tie (.classical χ) w k).mkSet vs) fun R => ∃ z, R = .set z ∧ (∀ u ∈ z, u ∈ vs) ∧
      ∀ v ∈ vs, ∀ P, Atoms χ w N v P → ∃ u ∈ z, Atoms χ w N u P := by
  unfold Ctx.mkSet
  split
  · exact Good.unknown
  have : ∀ (vs out : List Val), (∀ u ∈ vs, ∃ P, Atoms χ w N u P) → (∀ u ∈ out, ∃ P, Atoms χ w N u P) →
      Good (vs.foldlM (fun out v => do
        pure (if ← anyOf (out.map ((tie (.classical χ) w k).eq v)) then out else out ++ [v])) out)
        (fun r => (∀ u ∈ r, u ∈ out ∨ u ∈ vs) ∧ (∀ u ∈ out, u ∈ r) ∧
          ∀ v ∈ vs, ∀ P, Atoms χ w N v P → ∃ u ∈ r, Atoms χ w N u P) := by
    intro vs
    induction vs with
    | nil => intro out _ _; exact Good.pure ⟨fun u hu => .inl hu, fun _ h => h, fun _ h => nomatch h⟩
    | cons a vs ih =>
      intro out hv ho
      rw [List.foldlM_cons]
      obtain ⟨Pa, ha⟩ := hv a (.head _)
      -- `a` against each kept: an answer says all their predicates agree.
      have hany := anyOf_good (out.map fun u => ((tie (.classical χ) w k).eq a u,
        ∀ P P', Atoms χ w N a P → Atoms χ w N u P' → ∀ x, P x ↔ P' x)) fun q hq => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
        obtain ⟨P0, h0⟩ := ho u hu
        exact fun kn => let ⟨b, e, hb⟩ := eq_set_good k hk ha h0 kn
          ⟨b, e, fun hb1 P P' hP hP' => ((eq_set_good k hk hP hP').ok e).1 hb1, fun h => hb.2 (h Pa P0 ha h0)⟩
      rw [List.map_map] at hany
      refine Good.bind (Φ := fun r : List Val => (∀ u ∈ r, ∃ P, Atoms χ w N u P) ∧
          (∀ u ∈ r, u ∈ out ∨ u = a) ∧ (∀ u ∈ out, u ∈ r) ∧ ∀ P, Atoms χ w N a P → ∃ u ∈ r, Atoms χ w N u P)
        (hany.bind fun b hb => Good.pure ?_) fun r ⟨hr, h1, h2, h3⟩ =>
          (ih r (fun u hu => hv u (.tail _ hu)) hr).imp fun r' ⟨g1, g2, g3⟩ => ⟨?_, ?_, ?_⟩
      · cases b
        · refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => List.mem_append_left _ hu,
            fun P hP => ⟨a, List.mem_append_right _ (.head _), hP⟩⟩
          · rcases List.mem_append.1 hu with h | h
            · exact ho u h
            · rw [List.mem_singleton.1 h]; exact ⟨Pa, ha⟩
          · rcases List.mem_append.1 hu with h | h
            · exact .inl h
            · exact .inr (List.mem_singleton.1 h)
        · obtain ⟨q, hq, hp⟩ := hb.1 rfl
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
          refine ⟨ho, fun u hu => .inl hu, fun _ h => h, fun P hP => ?_⟩
          obtain ⟨P0, h0⟩ := ho u hu
          exact ⟨u, hu, h0.congr fun x => (hp P P0 hP h0 x).symm⟩
      · intro u hu
        rcases g1 u hu with h | h
        · rcases h1 u h with h | rfl
          · exact .inl h
          · exact .inr (.head _)
        · exact .inr (.tail _ h)
      · exact fun u hu => g2 u (h2 u hu)
      · intro v hv P hP
        rcases List.mem_cons.1 hv with rfl | hv
        · obtain ⟨u, hu, hA⟩ := h3 P hP; exact ⟨u, g2 u hu, hA⟩
        · exact g3 v hv P hP
  exact (this vs [] hv (fun _ h => nomatch h)).map fun r hr =>
    ⟨r, rfl, fun u hu => (hr.1 u hu).resolve_left (fun h => nomatch h), hr.2.2⟩

/-- Enumerating sets of atoms, as a set of sets. -/
theorem sets_mkSet (k) (hk : k ≤ N) {vs Q} (h : SetsOf χ w N vs Q) :
    Good ((tie (.classical χ) w k).mkSet vs) fun R => ∃ z, R = .set z ∧ SetsOf χ w N z Q :=
  (mkSet_sets_good k hk fun u hu => let ⟨P, hA, _⟩ := h.1 u hu; ⟨P, hA⟩).imp fun _ ⟨z, e, h1, h2⟩ =>
    ⟨z, e, fun u hu => h.1 u (h1 u hu), fun P hP => let ⟨v, hv, hA⟩ := h.2 P hP; h2 v hv P hA⟩

theorem SetsOf.append {N x y Q Q'} (hx : SetsOf χ w N x Q) (hy : SetsOf χ w N y Q') :
    SetsOf χ w N (x ++ y) fun P => Q P ∨ Q' P :=
  ⟨fun u hu => (List.mem_append.1 hu).elim (fun h => let ⟨P, hA, q⟩ := hx.1 u h; ⟨P, hA, .inl q⟩)
      fun h => let ⟨P, hA, q⟩ := hy.1 u h; ⟨P, hA, .inr q⟩,
   fun P hP => hP.elim (fun q => let ⟨u, hu, hA⟩ := hx.2 P q; ⟨u, List.mem_append_left _ hu, hA⟩)
      fun q => let ⟨u, hu, hA⟩ := hy.2 P q; ⟨u, List.mem_append_right _ hu, hA⟩⟩

/-- The sets of an enumerated set of sets a test keeps, `R` of each. -/
theorem sets_filter (k) (hk : k ≤ N) {l Q} (hl : SetsOf χ w N l Q) {p : Val → M Bool}
    {R : (Val → Prop) → Prop} (hp : ∀ u P, Atoms χ w N u P → Q P → Good (p u) (· = true ↔ R P)) :
    Good (l.filterM p >>= (tie (.classical χ) w k).mkSet)
      fun S => ∃ z, S = .set z ∧ SetsOf χ w N z fun P => Q P ∧ R P := by
  refine (filterM_split (Φ := fun u c => ∀ P, Atoms χ w N u P → Q P → (c = true ↔ R P))
    fun u hu => ?_).bind fun r ⟨h1, h2⟩ => sets_mkSet k hk ⟨fun u hu => ?_, fun P ⟨hq, hr⟩ => ?_⟩
  · obtain ⟨P0, h0, q0⟩ := hl.1 u hu
    exact fun kn => let ⟨c, e, _⟩ := hp u P0 h0 q0 kn
      ⟨c, e, fun P hP hq => (hp u P hP hq).ok e⟩
  · obtain ⟨hu, hΦ⟩ := h1 u hu
    obtain ⟨P0, h0, q0⟩ := hl.1 u hu
    exact ⟨P0, h0, q0, (hΦ P0 h0 q0).1 rfl⟩
  · obtain ⟨u, hu, hA⟩ := hl.2 P hq
    rcases h2 u hu with h | h
    · exact ⟨u, h, hA⟩
    · exact absurd ((h P hA hq).2 hr) (by simp)

/-- A value `=` to an enumeration of atoms: one with the same atoms. -/
theorem feq_set_atoms {l' : List Val} (ha : ∀ a ∈ l', a.atom) (v : Val) :
    v.feq (.set l') = true ↔ ∃ l, v = .set l ∧ ∀ a, a ∈ l ↔ a ∈ l' := by
  cases v with
  | set l =>
    rw [show ((Val.set l).feq (.set l') = true) = Feq (.set l) (.set l') from rfl, feq_set]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨l, rfl, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
      · obtain ⟨b, hb, e⟩ := h1 a h
        rwa [(feq_atom_iff (ha b hb) a).1 e]
      · obtain ⟨c, hc, e⟩ := h2 a h
        rwa [← (feq_atom_iff (ha a h) c).1 e]
    · rintro ⟨l0, e, h⟩
      cases e
      exact ⟨fun a h' => ⟨a, (h a).1 h', (feq_atom_iff (ha a ((h a).1 h')) a).2 rfl⟩,
        fun b hb => ⟨b, (h b).2 hb, (feq_atom_iff (ha b hb) b).2 rfl⟩⟩
  | _ => simp [Val.feq]

/-- A set of atoms with nothing kept unevaluated is an enumeration. -/
theorem Atoms.enum {N u P} (h : Atoms χ w N u P) (hg : u.ground) : Enum u P := by
  cases u with
  | set l => exact ⟨l, rfl, fun a ha => h.2.2.1 a ((h.2.2.2.1 l rfl a).1 ha), h.2.2.2.1 l rfl⟩
  | lazy _ => simp [Val.ground] at hg
  | _ => exact absurd h.isSet (by simp [Val.isSet])

/-- `CHOOSE` among enumerated atoms, those `Q` holds of: the choice. -/
theorem choose_some_good (hχ : Chooses χ) {l : List Val} (ha : ∀ u ∈ l, u.atom) (sat) {Q : Val → Prop}
    (hQ : ∀ v, Q v ↔ v ∈ l) (hex : ∃ v, Q v) :
    Good ((Oracle.classical χ).choose sat (some l)) (· = χ Q) := by
  obtain ⟨v0, hv0⟩ := hex
  cases l with
  | nil => exact absurd ((hQ v0).1 hv0) List.not_mem_nil
  | cons z rest =>
    simp only [Oracle.classical]
    split
    case isFalse => exact Good.unknown
    have e : (fun v => ∃ u ∈ z :: rest, v.feq u = true) = Q := by
      funext v
      apply propext
      rw [hQ]
      exact ⟨fun ⟨u, hu, h⟩ => (feq_atom_iff (ha u hu) v).1 h ▸ hu,
        fun h => ⟨v, h, (feq_atom_iff (ha v h) v).2 rfl⟩⟩
    rw [e]
    have hc := (hQ _).1 (hχ Q ⟨v0, hv0⟩)
    generalize χ Q = c at hc ⊢
    refine Good.pure ?_
    cases hfind : (z :: rest).find? c.feq with
    | none => exact absurd ((feq_atom_iff (ha c hc) c).2 rfl) (List.find?_eq_none.1 hfind c hc)
    | some u => exact ((feq_atom_iff (ha u (List.mem_of_find?_eq_some hfind)) c).1 (List.find?_some hfind)).symm

/-- `CHOOSE` from a set kept unevaluated, those `Q` holds of, where
`sat` is decided: the choice. -/
theorem choose_none_good {sat : Val → M Bool} {Q : Val → Prop}
    (hQ : decided sat → ∀ v, sat v = .ok true ↔ Q v) (hex : ∃ v, Q v) :
    Good ((Oracle.classical χ).choose sat none) (· = χ Q) := by
  simp only [Oracle.classical]
  split
  case isFalse => exact Good.unknown
  rename_i hd
  obtain ⟨v0, hv0⟩ := hex
  rw [if_pos ⟨v0, (hQ hd v0).2 hv0⟩]
  exact Good.pure (congrArg χ (funext fun v => propext (hQ hd v)))

/-- `\A` over an enumerated set of sets, where it answers. -/
theorem sets_all_good (k) {l Q} (hl : SetsOf χ w N l Q) {p : Val → M Bool} {R : (Val → Prop) → Prop}
    (hp : ∀ u P, Atoms χ w N u P → Q P → Good (p u) (· = true ↔ R P)) :
    Good ((tie (.classical χ) w k).all (.set l) p) (· = true ↔ ∀ P, Q P → R P) := by
  show Good (strictAll (l.map p)) _
  have := strictAll_good (l.map fun u => (p u, ∀ P, Atoms χ w N u P → Q P → R P)) fun q hq => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
    obtain ⟨P0, h0, q0⟩ := hl.1 u hu
    exact fun kn => let ⟨b, e, hb⟩ := hp u P0 h0 q0 kn
      ⟨b, e, fun hb1 P hP hq => ((hp u P hP hq).ok e).1 hb1, fun h => hb.2 (h P0 h0 q0)⟩
  rw [List.map_map] at this
  refine this.imp fun b hb => hb.trans ⟨fun h P hq => ?_, fun h q hq => ?_⟩
  · obtain ⟨u, hu, hA⟩ := hl.2 P hq
    exact h _ (List.mem_map.2 ⟨u, hu, rfl⟩) P hA hq
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hq
    exact fun P _ hq => h P hq

/-- A set of atoms in an enumerated set of sets, where it answers. -/
theorem sets_mem_good (k) (hk : k ≤ N) {A PA l Q} (hA : Atoms χ w N A PA) (hl : SetsOf χ w N l Q) :
    Good ((tie (.classical χ) w k).mem A (.set l)) (· = true ↔ Q PA) := by
  cases k with
  | zero => exact Good.unknown
  | succ j =>
    rw [tie_mem]; unfold Ctx.member
    have := anyOf_good (l.map fun u => ((tie (.classical χ) w j).eq A u,
      ∃ P, Atoms χ w N u P ∧ (∀ v, PA v ↔ P v) ∧ Q P)) fun q hq => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
      obtain ⟨P0, h0, q0⟩ := hl.1 u hu
      exact fun kn => let ⟨b, e, hb⟩ := eq_set_good j (by omega) hA h0 kn
        ⟨b, e, fun hb1 => ⟨P0, h0, hb.1 hb1, q0⟩,
          fun ⟨P, hP, hPA, _⟩ => ((eq_set_good j (by omega) hA hP).ok e).2 hPA⟩
    rw [List.map_map] at this
    refine this.imp fun b hb => hb.trans ⟨fun ⟨q, hq, h⟩ => ?_, fun hQ => ?_⟩
    · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hq
      obtain ⟨P, -, hPA, hP⟩ := h
      have : PA = P := funext fun v => propext (hPA v)
      exact this ▸ hP
    · obtain ⟨u, hu, hA'⟩ := hl.2 PA hQ
      exact ⟨_, List.mem_map.2 ⟨u, hu, rfl⟩, PA, hA', fun _ => Iff.rfl, hQ⟩

/-- `=` of two values of a kind, at any depth, where it answers. -/
theorem Fits.eq_good {Lj Lk} : ∀ {κ} (k), k ≤ Lk → k ≤ Lj → ∀ {d d' A B}, Fits χ w Lj Lk κ d A → Fits χ w Lj Lk κ d' B →
    Good ((tie (.classical χ) w k).eq A B) (· = true ↔ d.eqv d')
  | .atom, k, _, hkj, _, _, A, _, ⟨_, e⟩, ⟨hB, e'⟩ => by
    subst e e'; exact (Ref.eq_good k hB A).imp fun b hb => by simpa [D.eqv] using hb
  | .set, k, hk, hkj, _, _, _, _, ⟨_, e, hA⟩, ⟨_, e', hB⟩ => by
    subst e e'; exact eq_set_good k hkj hA hB
  | .bool, k, _, hkj, _, _, _, _, ⟨a, e, ha, p, hp⟩, ⟨b, e', hb, q, hq⟩ => by
    subst e e' hp hq
    cases k with
    | zero => exact Good.unknown
    | succ j =>
      rw [tie_eq]
      exact Good.pure (by simp only [D.eqv, D.holds] at ha hb ⊢; rw [← ha, ← hb]; cases a <;> cases b <;> simp)
  | .sets, k, hk, hkj, _, _, _, _, ⟨Q, e, x, rfl, hx⟩, ⟨Q', e', y, rfl, hy⟩ => by
    subst e e'
    cases k with
    | zero => exact Good.unknown
    | succ j =>
    rw [tie_eq]
    show Good _ (· = true ↔ ∀ P, Q P ↔ Q' P)
    simp only [Ctx.equal]
    -- Each element of one in the other, as each predicate fitting it says.
    have side : ∀ {x y Q Q'}, SetsOf χ w Lj x Q → SetsOf χ w Lj y Q' →
        ∀ q ∈ x.map fun u => ((tie (.classical χ) w j).mem u (.set y), ∀ P, Atoms χ w Lj u P → Q P → Q' P),
        Good q.1 (· = true ↔ q.2) := by
      intro x y Q Q' hx hy q hq
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
      obtain ⟨P0, h0, q0⟩ := hx.1 u hu
      exact fun kn => let ⟨b, e, hb⟩ := sets_mem_good j (by omega) h0 hy kn
        ⟨b, e, fun hb1 P hP _ => ((sets_mem_good j (by omega) hP hy).ok e).1 hb1, fun h => hb.2 (h P0 h0 q0)⟩
    have := allOf_good ((x.map fun u => ((tie (.classical χ) w j).mem u (.set y), ∀ P, Atoms χ w Lj u P → Q P → Q' P)) ++
        (y.map fun u => ((tie (.classical χ) w j).mem u (.set x), ∀ P, Atoms χ w Lj u P → Q' P → Q P)))
      fun q hq => (List.mem_append.1 hq).elim (side hx hy q) (side hy hx q)
    simp only [List.map_append, List.map_map] at this
    refine this.imp fun b hb => hb.trans ⟨fun h P => ⟨fun hP => ?_, fun hP => ?_⟩, fun h q hq => ?_⟩
    · obtain ⟨u, hu, hA⟩ := hx.2 P hP
      exact h _ (List.mem_append_left _ (List.mem_map.2 ⟨u, hu, rfl⟩)) P hA hP
    · obtain ⟨u, hu, hA⟩ := hy.2 P hP
      exact h _ (List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩)) P hA hP
    · rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨u, -, rfl⟩ := List.mem_map.1 hq
      · exact fun P _ hP => (h P).1 hP
      · exact fun P _ hP => (h P).2 hP
  | .fcn κ, k, hk, hkj, _, _, F, H, ⟨P, G, e, hF⟩, ⟨Q, K, e', hH⟩ => by
    subst e e'
    cases k with
    | zero => exact Good.unknown
    | succ j =>
    rw [tie_eq]
    show Good _ (· = true ↔ (∀ v, P v ↔ Q v) ∧ ∀ v, P v → (G v).eqv (K v))
    -- Each value against the other's at the same atom, once the domains agree.
    have at_ : ∀ {A B : Val → M Val}, (∀ v, P v → Good (A v) (Fits χ w Lj Lk κ (G v))) →
        (∀ v, Q v → Good (B v) (Fits χ w Lj Lk κ (K v))) → (∀ v, P v ↔ Q v) → ∀ v, P v →
        Good (A v >>= fun a => B v >>= fun b => (tie _ w j).eq a b) (· = true ↔ (G v).eqv (K v)) :=
      fun hA hB hPQ v hv => (hA v hv).bind fun _ ha => (hB v ((hPQ v).1 hv)).bind fun _ hb =>
        Fits.eq_good j (by omega) (by omega) ha hb
    -- Domains first: unequal, `false`; equal, the values decide.
    have dom : ∀ {r : M Bool} {SA SB}, Atoms χ w Lj SA P → Atoms χ w Lj SB Q → ((∀ v, P v ↔ Q v) →
          Good r (· = true ↔ ∀ v, P v → (G v).eqv (K v))) →
        Good (do if !(← (tie _ w j).eq SA SB) then return false
                 r)
          (· = true ↔ (∀ v, P v ↔ Q v) ∧ ∀ v, P v → (G v).eqv (K v)) :=
      fun hSA hSB hr => (eq_set_good j (by omega) hSA hSB).bind fun b hb => by
        cases b
        · exact Good.pure (by simp only [Bool.false_eq_true, false_iff] at hb ⊢; exact fun h => hb h.1)
        · exact (hr (hb.1 rfl)).imp fun c hc => hc.trans ⟨fun h => ⟨hb.1 rfl, h⟩, And.right⟩
    rcases hF.2 with ⟨x, rfl, hx, -⟩ | ⟨SA, _, _, _, _, rfl, hSA, -⟩ <;>
    rcases hH.2 with ⟨y, rfl, -⟩ | ⟨SB, _, _, _, _, rfl, hSB, -⟩
    · simp only [Ctx.equal]
      refine dom (atoms_set hF.1 hF.keys) (atoms_set hH.1 hH.keys) fun hPQ => ?_
      have := allOf_good (x.map fun p => ((tie _ w j).app (.fcn y) p.1 >>= (tie _ w j).eq p.2,
        (G p.1).eqv (K p.1))) fun q hq => by
        obtain ⟨⟨v, u⟩, hp, rfl⟩ := List.mem_map.1 hq
        obtain ⟨hv, hu⟩ := hx v u hp
        exact (hH.app (i := j) (by omega) (by omega) ((hPQ v).1 hv)).bind fun _ hb => Fits.eq_good j (by omega) (by omega) hu hb
      rw [List.map_map] at this
      refine this.imp fun b hb => hb.trans ⟨fun h v hv => ?_, fun h q hq => ?_⟩
      · obtain ⟨⟨_, u⟩, hp, rfl⟩ := List.mem_map.1 ((hF.keys v).2 hv)
        exact h _ (List.mem_map.2 ⟨_, hp, rfl⟩)
      · obtain ⟨⟨v, u⟩, hp, rfl⟩ := List.mem_map.1 hq
        exact h v (hx v u hp).1
    all_goals
      simp only [Ctx.equal, Val.isFcn, Bool.and_self, ite_true, Ctx.domain, pure_bind]
      first
      | exact dom (atoms_set hF.1 hF.keys) hSB fun hPQ => all_good (N := Lj) j (by omega) (atoms_set hF.1 hF.keys)
          (at_ (fun v hv => hF.app (i := j) (by omega) (by omega) hv) (fun v hv => hH.app (i := j) (by omega) (by omega) hv) hPQ)
      | exact dom hSA (atoms_set hH.1 hH.keys) fun hPQ => all_good (N := Lj) j (by omega) hSA
          (at_ (fun v hv => hF.app (i := j) (by omega) (by omega) hv) (fun v hv => hH.app (i := j) (by omega) (by omega) hv) hPQ)
      | exact dom hSA hSB fun hPQ => all_good (N := Lj) j (by omega) hSA
          (at_ (fun v hv => hF.app (i := j) (by omega) (by omega) hv) (fun v hv => hH.app (i := j) (by omega) (by omega) hv) hPQ)

/-- `[F EXCEPT !ks = e]` down a path of atoms, at a depth up to `N`, where
it answers: the update `den` gives. -/
theorem update_good {j₀ k₀ n σ ρ e} (hn : n ≤ k₀) {Fe : D → D} {κ'} :
    ∀ {ks : List Val} {κ d F}, (∀ k ∈ ks, k.atom) → κ.deep ks.length → κ.at ks.length = κ' →
    (∀ v d', Fits χ w j₀ k₀ κ' d' v →
      Good ((tie (.classical χ) w n).ev σ (("@", .val v) :: ρ) e) (Fits χ w j₀ k₀ κ' (Fe d'))) →
    Fits χ w j₀ k₀ κ d F →
    Good ((tie (.classical χ) w n).update σ ρ F ks e) (Fits χ w j₀ k₀ κ (d.update (ks.map .atom) Fe))
  | [], _, d, F, _, _, hκ', he, hF => by
    rw [List.length_nil, Kind.at_zero] at hκ'
    subst hκ'
    simp only [Ctx.update, List.map_nil, D.update]
    exact he F d hF
  | K :: ks, .fcn κ, _, F, ha, hd, hκ', he, ⟨P, G, rfl, hF⟩ => by
    rcases hF.2 with ⟨g, rfl, hg, hc⟩ | ⟨S, x, b, ρ0, σ0, rfl, -⟩
    · simp only [Ctx.update, List.map_cons]
      refine (mapM_good (Φ := fun p q => q.1 = p.1 ∧
          (p.1 = K → Fits χ w j₀ k₀ κ ((G p.1).update (ks.map .atom) Fe) q.2) ∧ (p.1 ≠ K → q.2 = p.2))
          fun p hp => ?_).map fun g' hz => ⟨P, _, by simp only [D.update]; rfl, ?_⟩
      · obtain ⟨k', v⟩ := p
        obtain ⟨hP, hv⟩ := hg k' v hp
        refine (eq_good n (hF.1 k' hP) K).bind fun c hc => ?_
        cases c
        · have hne : K ≠ k' := fun h => by simp_all
          exact Good.pure ⟨rfl, fun h => absurd h.symm hne, fun _ => rfl⟩
        · obtain rfl := hc.1 rfl
          exact (update_good hn (fun k hk => ha k (.tail _ hk)) hd hκ' he hv).bind fun R hR =>
            Good.pure ⟨rfl, fun _ => hR, fun h => absurd rfl h⟩
      · refine ⟨hF.1, .inl ⟨g', rfl, fun v u hvu => ?_, fun v hv => ?_⟩⟩
        · obtain ⟨⟨k', v0⟩, hp, e1, h2, h3⟩ := hz.right _ hvu
          simp only at e1 h2 h3
          subst e1
          obtain ⟨hP, hv0⟩ := hg _ _ hp
          by_cases hk : v = K
          · subst hk
            refine ⟨hP, ?_⟩
            simp only [ite_true]
            exact h2 rfl
          · obtain rfl := h3 hk
            exact ⟨hP, by simpa [hk] using hv0⟩
        · obtain ⟨u, hu⟩ := hc v hv
          obtain ⟨⟨k', u'⟩, hq, e1, -⟩ := hz.left _ hu
          simp only at e1
          exact ⟨u', e1 ▸ hq⟩
    · simp only [Ctx.update]
      exact Good.unknown
  | _ :: _, .atom, _, _, _, hd, _, _, _ | _ :: _, .set, _, _, _, hd, _, _, _
  | _ :: _, .bool, _, _, _, hd, _, _, _ | _ :: _, .sets, _, _, _, hd, _, _, _ => hd.elim

theorem Holds.force {j k δ κ e R i} (hi : i ≤ k) (hij : i ≤ j) (h : Holds χ w j k δ κ e R) :
    Good ((tie (.classical χ) w i).force R) (Holds χ w j k δ κ e) := Fits.force hi hij h

theorem asBool_good {j k δ e} {r : M Val} (h : Good r (Holds χ w j k δ .bool e)) :
    Good (r >>= asBool) (· = true ↔ (den δ e).holds) :=
  h.bind fun _ ⟨b, e, hb, _⟩ => by rw [e]; exact Good.pure hb

/-- The set a binder ranges over, in order. -/
theorem set_arg_good {j k ρ δ s n σ} (h : Good (sem (.classical χ) w n σ ρ s) (Holds χ w j k δ .set s)) :
    Good ((tie (.classical χ) w n).ev σ ρ s >>= (tie (.classical χ) w n).force)
      fun S => Holds χ w j k δ .set s S ∧ Canon S :=
  Good.bind (Φ := fun S => Holds χ w j k δ .set s S ∧ Canon S)
    (fun k => let ⟨S, e, hS⟩ := h k; ⟨S, e, hS, sem_canon e⟩)
    fun S ⟨⟨P, d, hA⟩, hc⟩ => by rw [force_pure _ (.inr hA.isSet)]; exact Good.pure ⟨⟨P, d, hA⟩, hc⟩

/-- `f[a]`: the function is not forced. -/
theorem strictApp_good {σ ρ f a n} {Φf Φa Ψ : Val → Prop}
    (hf : Good (sem (.classical χ) w n σ ρ f) Φf) (ha : Good (sem (.classical χ) w n σ ρ a) Φa)
    (hs : ∀ F A, Φf F → Φa A → Good ((tie (.classical χ) w n).app F A) Ψ) :
    Good (Ctx.op.strictOp (tie (.classical χ) w n) σ ρ "app" [f, a]) Ψ := by
  unfold Ctx.op.strictOp
  have two : ∀ {g : Expr → M Val}, [f, a].mapM g = (do let F ← g f; let A ← g a; pure [F, A]) := by
    intro g; simp [List.mapM_cons]
  simp only [two, bind_assoc]
  refine hf.bind fun F hF => ha.bind fun A hA => ?_
  simp only [pure_bind, beq_self_eq_true, ite_true]
  rw [strict_two _ (by decide) (by decide) (by decide)]
  exact hs F A hF hA

/-- A recursive function, kept unevaluated, to values of a plain kind:
where its body at each `(j', k')` below `(j, k)`, the same level less
deep or a lower level, with the function as claimed there, is as claimed
there, the function is as claimed at `(j, k)`. By induction on the
level, then on the depth: below the depth, the function the body applies
is as claimed. -/
theorem recfcn_fits {κ} (hκ : κ.plain) {j k S x e ρ σ P G}
    (hP : ∀ v, P v → v.atom) (hS : Atoms χ w j S P) (hn : ∀ l, S = .set l → l.Nodup)
    (ih : ∀ j' k', (j' = j ∧ k' < k) ∨ (j' < j ∧ k' ≤ j') →
      ∀ F, Fits χ w j' k' (.fcn κ) (.fcn P G) F → F = .lazy (.fcn S x e ρ σ) → ∀ i ≤ k', ∀ a, P a →
      Good ((tie (.classical χ) w i).ev σ ((x, .val a) :: ("$self", .val F) :: ρ) e)
        (Fits χ w j' k' κ (G a))) :
    Fits χ w j k (.fcn κ) (.fcn P G) (.lazy (.fcn S x e ρ σ)) := by
  -- Below `j`, at each level, by induction on it, then on the depth.
  have E : ∀ j', j' < j → ∀ i < j', ∀ a, P a →
      Good ((tie (.classical χ) w i).ev σ ((x, .val a) :: ("$self", .val (.lazy (.fcn S x e ρ σ))) :: ρ) e)
        (Fits χ w j' j' κ (G a)) := by
    intro j'
    induction j' using Nat.strongRecOn with
    | _ j' ihj =>
      intro hj i
      induction i using Nat.strongRecOn with
      | _ i ihi =>
        intro hi a ha
        have hF : Fits χ w j' i (.fcn κ) (.fcn P G) (.lazy (.fcn S x e ρ σ)) :=
          ⟨P, G, rfl, hP, .inr ⟨S, x, e, ρ, σ, rfl, hS.mono (by omega), hn,
            fun i' hi' a' ha' => (ihi i' hi' (by omega) a' ha').imp fun _ h => Fits.plain hκ h,
            fun i' hi' a' ha' => ihj (j' - 1) (by omega) (by omega) i' hi' a' ha'⟩⟩
        exact (ih j' i (.inr ⟨hj, by omega⟩) _ hF rfl i (Nat.le_refl _) a ha).imp fun _ h => Fits.plain hκ h
  refine ⟨P, G, rfl, hP, .inr ⟨S, x, e, ρ, σ, rfl, hS, hn, ?_, fun i hi a ha => E (j - 1) (by omega) i hi a ha⟩⟩
  -- At `j`, below `k`, by induction on the depth.
  intro i
  induction i using Nat.strongRecOn with
  | _ i ihi =>
    intro hi a ha
    have hF : Fits χ w j i (.fcn κ) (.fcn P G) (.lazy (.fcn S x e ρ σ)) :=
      ⟨P, G, rfl, hP, .inr ⟨S, x, e, ρ, σ, rfl, hS, hn,
        fun i' hi' a' ha' => (ihi i' hi' (by omega) a' ha').imp fun _ h => Fits.plain hκ h,
        fun i' hi' a' ha' => E (j - 1) (by omega) i' hi' a' ha'⟩⟩
    exact (ih j i (.inl ⟨rfl, hi⟩) _ hF rfl i (Nat.le_refl _) a ha).imp fun _ h => Fits.plain hκ h

variable (χ w) in
/-- The fragment's theorem at `(j, k)`: an expression of the fragment at
`(j, k)`, at each depth up to `k`, is `unknown` or has a value as its
denotation says at `(j, k)`. -/
def Sound (j k : Nat) : Prop := ∀ {ρ δ κ e}, Frag χ w j k ρ δ κ e →
  ∀ n ≤ k, ∀ σ, Good (sem (.classical χ) w n σ ρ e) (Holds χ w j k δ κ e)

/-- A case of the fragment at `(j, k)`. -/
local macro "fragcase" : tactic =>
  `(tactic| (intro hj hk; subst hj hk; try simp only [eq_self_iff_true, true_implies] at *))

/-- The theorem at `(j, k)`, by induction on the expression, given it at
each `(j', k')` below: a lower level, or the same level less deep. -/
theorem Frag.sound_step {j k} (hkj : k ≤ j) (ihj : ∀ j' < j, ∀ k' ≤ j', Sound χ w j' k')
    (ihk : ∀ k' < k, Sound χ w j k') :
    ∀ {j₀ k₀ ρ δ κ e}, Frag χ w j₀ k₀ ρ δ κ e → j = j₀ → k = k₀ →
      ∀ n ≤ k, ∀ σ, Good (sem (.classical χ) w n σ ρ e) (Holds χ w j k δ κ e) := by
  intro j₀ k₀ ρ δ κ e h
  induction h with
  | int _ | str _ | bool _ =>
    fragcase
    exact sem_good fun n hnN σ => Good.pure ⟨rfl, by simp [den]⟩
  | val hx hV =>
    fragcase
    exact sem_good fun n hnN σ => by
      simp only [Ctx.eval, Ctx.lookup, hx]
      exact Good.pure hV
  | @defn _ _ ρ' _ x d ρ'' _ _ hx _ hd ih =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hx : (tie (.classical χ) w n).lookup ρ' x = some (.expr d ρ'') := by
      unfold Ctx.lookup; rw [tie_w]; exact hx
    simp only [Ctx.eval, hx]
    exact (ih n (by omega) σ).imp fun R hR => (Holds.congr (by simp only [den, hd])).2 hR
  | letIn _ ih =>
    fragcase
    exact sem_good fun n hnN σ => (ih n (by omega) σ).imp fun R hR => (Holds.congr (by simp only [den])).2 hR
  | @call _ _ ρ' _ o args ps body ρ'' _ _ hx hn _ hd ih =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hx : (tie (.classical χ) w n).lookup ρ' o = some (.op ps body ρ'') := by
      unfold Ctx.lookup; rw [tie_w]; exact hx
    have hargs : args.map ((tie (.classical χ) w n).arg ρ') = args.map (argDef w ρ') :=
      List.map_congr_left fun a _ => arg_eq _ (tie_w ..) ρ' a
    show Good ((tie _ w n).op σ ρ' o args) _
    rw [op_call _ hx]
    simp only [hn, bne_self_eq_false, Bool.false_eq_true, ite_false, hargs]
    exact (ih n (by omega) σ).imp fun R hR => (Holds.congr hd).2 hR
  | @letOp _ _ ρ' δ' f ps d body _ hp _ ih =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have : ps.isEmpty = false := by cases ps <;> simp_all
    simp only [Ctx.eval, this, Bool.false_eq_true, ite_false]
    exact (ih n (by omega) σ).imp fun R hR => (Holds.congr (by cases ps <;> simp_all [den])).2 hR
  | @lit _ _ ρ' δ' ts hl _ ih =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    refine strictOp_good (by decide) (fun t ht => ih t ht n (by omega) σ) (fun _ _ h => h.force (by omega) (by omega)) fun vs hz => ?_
    have h1 := hz.left
    have h2 := hz.right
    have hva : ∀ v ∈ vs, v.atom ∧ ∃ t ∈ ts, den _ t = .atom v := fun v hv => by
      obtain ⟨t, ht, a, d⟩ := h2 v hv
      exact ⟨a, t, ht, d⟩
    have hP : ∀ v, D.atom v ∈ dens _ ts ↔ v ∈ vs := fun v => by
      rw [dens_eq]
      refine ⟨fun hv => ?_, fun hv => ?_⟩
      · obtain ⟨t, ht, d⟩ := List.mem_map.1 hv
        obtain ⟨u, hu, -, d'⟩ := h1 t ht
        rw [d', D.atom.injEq] at d
        exact d ▸ hu
      · obtain ⟨t, ht, d⟩ := (hva v hv).2
        exact List.mem_map.2 ⟨t, ht, d⟩
    exact (atoms_mkSet (P := fun v => D.atom v ∈ dens _ ts) (fun v h => (hva v ((hP v).1 h)).1)
      fun v => (hP v).symm).imp fun R hR => ⟨_, by
        simp only [den]
        refine D.lit_atoms fun d hd => ?_
        rw [dens_eq] at hd
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd
        obtain ⟨u, -, -, d'⟩ := h1 t ht
        exact ⟨u, d'⟩, hR⟩
  | cup hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n (by omega) σ) (ihb n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) (fun _ h => h.force (by omega) (by omega))
      fun A B ⟨P, dP, hA⟩ ⟨Q, dQ, hB⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact (strict2_cup n hA hB).imp fun R hR => ⟨_, by simp [den, dP, dQ, D.mem], hR⟩
  | cap hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n (by omega) σ) (ihb n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) (fun _ h => h.force (by omega) (by omega))
      fun A B ⟨P, dP, hA⟩ ⟨Q, dQ, hB⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact (strict2_cap n (by omega) hA hB).imp fun R hR => ⟨_, by simp [den, dP, dQ, D.mem], hR⟩
  | diff hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n (by omega) σ) (ihb n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) (fun _ h => h.force (by omega) (by omega))
      fun A B ⟨P, dP, hA⟩ ⟨Q, dQ, hB⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact (strict2_diff n (by omega) hA hB).imp fun R hR => ⟨_, by simp [den, dP, dQ, D.mem], hR⟩
  | eq hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_eq_same _ (hl.lookup n)]
    split
    · rename_i hs
      cases Expr.eq_of_same _ hs
      exact Good.pure ⟨true, rfl, by simp [den, D.holds, D.eqv_refl], _, rfl⟩
    · exact strictOp2_good (by decide) (iha n (by omega) σ) (ihb n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) (fun _ h => h.force (by omega) (by omega))
        fun A B hA hB => by
          rw [strict_two _ (by decide) (by decide) (by decide)]
          simp only [Ctx.strict2]
          exact (Fits.eq_good n (by omega) (by omega) hA hB).map fun b hb => ⟨b, rfl, by simp only [den, D.holds]; exact hb, _, rfl⟩
  | mem hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n (by omega) σ) (ihb n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) (fun _ h => h.force (by omega) (by omega))
      fun A B ⟨_, dA⟩ ⟨P, dP, hB⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        simp only [Ctx.strict2]
        exact (hB.mem (by omega) A).map fun b hb => ⟨b, rfl, by simp [den, dA, dP, D.holds, D.mem]; exact hb, _, rfl⟩
  | sub hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n (by omega) σ) (ihb n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) (fun _ h => h.force (by omega) (by omega))
      fun A B ⟨P, dP, hA⟩ ⟨Q, dQ, hB⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        simp only [Ctx.strict2, Ctx.subseteq]
        exact (all_good n (by omega) hA fun v _ => hB.mem (by omega) v).map fun b hb =>
          ⟨b, rfl, by simp [den, dP, dQ, D.holds, D.mem]; exact hb, _, rfl⟩
  | and hl _ _ ihp ihq =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (ihp n (by omega) σ) (ihq n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) (fun _ h => h.force (by omega) (by omega))
      fun A B ⟨a, ea, ha, _⟩ ⟨b, eb, hb, _⟩ => by
        subst ea eb
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact Good.pure ⟨a && b, by simp, by
          simp only [den]; rw [Bool.and_eq_true]; exact and_congr ha hb, _, rfl⟩
  | or hl _ _ ihp ihq =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (ihp n (by omega) σ) (ihq n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) (fun _ h => h.force (by omega) (by omega))
      fun A B ⟨a, ea, ha, _⟩ ⟨b, eb, hb, _⟩ => by
        subst ea eb
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact Good.pure ⟨a || b, rfl, by
          simp only [den]; rw [Bool.or_eq_true]; exact or_congr ha hb, _, rfl⟩
  | not hl _ ihp =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp1_good (by decide) (ihp n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) fun A ⟨a, ea, ha, _⟩ => by
      subst ea
      rw [strict_one _ (by decide) (by decide) (by decide)]
      exact Good.pure ⟨!a, rfl, by
        simp only [den]
        exact ⟨fun h hp => by simp [ha.2 hp] at h, fun h => by
          cases a
          · rfl
          · exact absurd (ha.1 rfl) h⟩, _, rfl⟩
  | @fcn _ _ ρ' δ' x s e κ _ hbody ihs ihe =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .fcn x S e) _
    refine (set_arg_good (ihs n (by omega) σ)).bind fun S ⟨⟨P, dP, hS⟩, hc⟩ => ?_
    have body : ∀ v, P v → ∀ ρ'', (∀ y, y ≠ "$self" → ρ''.lookup y = ((x, .val v) :: ρ').lookup y) →
        ∀ i ≤ k, ∀ σ', Good (sem (.classical χ) w i σ' ρ'' e) (Holds χ w j k (δ'.bind x (.atom v)) κ e) :=
      fun v hv => ihe v (by rw [dP]; exact hv)
    -- Below `j - 1`, one level down.
    have deep : ∀ v, P v → ∀ ρ'', (∀ y, y ≠ "$self" → ρ''.lookup y = ((x, .val v) :: ρ').lookup y) →
        ∀ i < j - 1, ∀ σ', Good (sem (.classical χ) w i σ' ρ'' e)
          (Holds χ w (j - 1) (j - 1) (δ'.bind x (.atom v)) κ e) :=
      fun v hv ρ'' hρ i hi σ' => ihj (j - 1) (by omega) (j - 1) (Nat.le_refl _)
        ((hbody v (by rw [dP]; exact hv) ρ'' hρ).mono (Below.down j k (by omega))) i (by omega) σ'
    have self : ∀ (a F : Val) y, y ≠ "$self" →
        List.lookup y ((x, .val a) :: ("$self", .val F) :: ρ') = ((x, .val a) :: ρ').lookup y := by
      intro a F y hy
      simp only [List.lookup]
      split
      · rfl
      · have : (y == "$self") = false := by simpa using hy
        simp [this]
    have dF : den δ' (.bind .fcn x s e) = .fcn P fun v => den (δ'.bind x (.atom v)) e := by
      simp only [den, dP]; rfl
    unfold Ctx.binder
    simp only
    split
    · rename_i l _
      have hl := hS.2.2.2.1 l rfl
      have ha : ∀ u ∈ l, u.atom := fun u hu => hS.2.2.1 u ((hl u).1 hu)
      refine (mapM_pairs (Φ := fun v R => Holds χ w j k (δ'.bind x (.atom v)) κ e R)
        fun v hv => body v ((hl v).1 hv) _ (fun _ _ => rfl) n (by omega) σ).bind fun g ⟨eg, hg⟩ => ?_
      refine (mkFcn_good n (fun p hp => ha _ (eg ▸ List.mem_map_of_mem hp))
        (eg ▸ nodup_atoms hc ha)).imp fun R e' => ⟨_, _, dF, ?_⟩
      subst e'
      refine ⟨hS.2.2.1, .inl ⟨g, rfl, fun v u hvu => ?_, fun v hv => ?_⟩⟩
      · have hv : v ∈ l := eg ▸ List.mem_map_of_mem (f := Prod.fst) hvu
        exact ⟨(hl v).1 hv, hg _ hvu⟩
      · obtain ⟨p, hp, e''⟩ := List.mem_map.1 (show v ∈ g.map Prod.fst from eg ▸ (hl v).2 hv)
        exact ⟨p.2, e'' ▸ hp⟩
    · rename_i hne
      simp only [hS.isSet, ite_true]
      exact Good.pure ⟨_, _, dF, hS.2.2.1, .inr ⟨S, x, e, ρ', σ, rfl, hS, fun l h => absurd h (hne l),
        fun i hi a ha => body a ha _ (self a _) i (by omega) σ,
        fun i hi a ha => deep a ha _ (self a _) i hi σ⟩⟩
  | @app _ _ ρ' δ' f a κ hl _ _ hd ihf iha =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictApp_good (ihf n (by omega) σ) (iha n (by omega) σ) fun F A ⟨P, G, dF, hF⟩ ⟨_, dA⟩ => by
      obtain ⟨u, du, hu⟩ := hd
      rw [dA, D.atom.injEq] at du
      subst du
      have hP : P A := by simpa [den, dF, D.mem] using hu
      have e : den δ' (.op "app" [f, a]) = G A := by simp [den, dF, dA]
      exact (hF.app (by omega) (by omega) hP).imp fun R hR => show Fits χ w j k κ _ R by rw [e]; exact hR
  | domain hl _ ihf =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp1_good (by decide) (ihf n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) fun F ⟨P, G, dF, hF⟩ => by
      rw [strict_one _ (by decide) (by decide) (by decide)]
      exact hF.domain.imp fun R hR => ⟨P, by simp [den, dF], hR⟩
  | @tuple _ _ ρ' δ' ts κ hl _ ih =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    refine strictOp_good (by decide) (fun t ht => ih t ht n (by omega) σ) (fun _ _ h => h.force (by omega) (by omega)) fun vs hz => ?_
    show Good (pure (Ref.tuple vs)) _
    have hlen : (dens δ' ts).length = ts.length := by simp [dens_eq]
    refine Good.pure ⟨_, _, by simp only [den]; rfl, ?_⟩
    rw [tuple_keys, hz.1]
    refine fcn_table ?_ (fun p hp => keys_atom (List.of_mem_zip hp).1) (fun k u hku => ?_) fun p hp => ?_
    · rw [List.map_fst_zip (by simp [hlen, keys])]; exact keys_nodup _
    · obtain ⟨t, h1, h2⟩ := mem_zip3 (l₂ := ts) (by simp [keys]) hz.1 hku
      refine ⟨den δ' t, ?_, hz.2 (t, u) h2⟩
      rw [dens_eq, List.zip_map_right]
      exact List.mem_map.2 ⟨_, h1, rfl⟩
    · exact mem_zip_left (by simp [hz.1, keys]) (List.of_mem_zip hp).1
  | @record _ _ ρ' δ' fields κ hn _ ih =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    simp only [Ctx.eval]
    refine (mapM_good (Φ := fun fe p => p.1 = .str fe.1 ∧ Holds χ w j k δ' κ fe.2 p.2)
      fun fe hfe => ?_).bind fun g hz => ?_
    · exact (ih fe hfe n (by omega) σ).bind fun R hR => Good.pure ⟨rfl, hR⟩
    have hkeys : (fields.map fun fe => Val.str fe.1).Nodup := by
      rw [show (fields.map fun fe => Val.str fe.1) = (fields.map Prod.fst).map Val.str by simp]
      exact nodup_map (fun a b e => by cases e; rfl) hn
    refine (mkFcn_good n (fun p hp => ?_) (by rw [hz.map fun _ _ h => h.1]; exact hkeys)).imp
      fun R e' => ⟨_, _, by simp only [den]; rfl, ?_⟩
    · obtain ⟨fe, -, h1, -⟩ := hz.right p hp; rw [h1]; rfl
    subst e'
    rw [denFields_eq]
    refine fcn_table (by rw [List.map_map]; exact hkeys) (fun p hp => ?_) (fun k u hku => ?_) fun p hp => ?_
    · obtain ⟨fe, -, rfl⟩ := List.mem_map.1 hp; rfl
    · obtain ⟨fe, hfe, h1, hu⟩ := hz.right _ hku
      simp only at h1
      exact ⟨_, List.mem_map.2 ⟨fe, hfe, by rw [h1]⟩, hu⟩
    · obtain ⟨fe, hfe, rfl⟩ := List.mem_map.1 hp
      obtain ⟨⟨k, u⟩, hb, h1, -⟩ := hz.left fe hfe
      simp only at h1
      exact ⟨u, h1 ▸ hb⟩
  | @except _ _ ρ' δ' f us κ _ _ hd _ ihf ihk ihe =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    simp only [Ctx.eval]
    -- The updates one by one, each as `den` gives it.
    have fold : ∀ vs : List (List Expr × Expr), (∀ u ∈ vs, u ∈ us) → ∀ d F, Fits χ w j k (.fcn κ) d F →
        Good (vs.foldlM (fun v (u : List Expr × Expr) => do
            (tie (.classical χ) w n).update σ ρ' v (← u.1.mapM ((tie (.classical χ) w n).ev σ ρ')) u.2) F)
          (Fits χ w j k (.fcn κ) (denUpdates δ' d vs)) := by
      intro vs
      induction vs with
      | nil => exact fun _ d F hF => Good.pure hF
      | cons u vs ih =>
        intro hsub d F hF
        have hu := hsub u (.head _)
        simp only [List.foldlM_cons, denUpdates]
        refine ((mapM_good (Φ := fun t K => Holds χ w j k δ' .atom t K)
          fun t ht => ihk u hu t ht n hn σ).bind fun ks hz => ?_).bind
          fun F' hF' => ih (fun u hu => hsub u (.tail _ hu)) _ F' hF'
        rw [dens_eq, ← hz.map fun _ _ h => h.2.symm]
        exact update_good hn (fun k hk => let ⟨_, _, h⟩ := hz.right k hk; h.1) (hz.1 ▸ hd u hu)
          (by rw [hz.1]) (fun v d' h => ihe u hu j k (Below.refl j k) v d' h rfl rfl n hn σ) hF
    exact ((ihf n hn σ).bind fun F hF => hF.force hn (by omega)).bind fun F hF => fold us (fun _ h => h) _ F hF
  | @choose _ _ ρ' δ' x s p hχ hδ _ _ hex ihs ihp =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .choose x S p) _
    refine (set_arg_good (ihs n hn σ)).bind fun S ⟨⟨P, dP, hS⟩, _hc⟩ => ?_
    have test : ∀ v, P v → Good ((tie (.classical χ) w n).ev σ ((x, .val v) :: ρ') p >>= asBool)
        (· = true ↔ (den (δ'.bind x (.atom v)) p).holds) := fun v hv =>
      asBool_good (ihp v (by rw [dP]; exact hv) n hn σ)
    simp only [dP, D.mem] at hex
    -- What it takes: χ's choice, an atom of the set.
    have fits : Fits χ w j k .atom (den δ' (.bind .choose x s p))
        (χ fun v => P v ∧ (den (δ'.bind x (.atom v)) p).holds) :=
      ⟨hS.2.2.1 _ (hχ _ hex).1, by simp only [den, dP, D.mem, hδ]⟩
    unfold Ctx.binder
    simp only
    rw [tie_O]
    split
    · rename_i l _
      have hl := hS.2.2.2.1 l rfl
      refine (filterM_good fun v hv => test v ((hl v).1 hv)).bind fun r hr => ?_
      exact (choose_some_good hχ (fun u hu => hS.2.2.1 u ((hl u).1 ((hr u).1 hu).1)) _
        (fun v => by rw [hr, hl]) hex).imp fun R e => e ▸ fits
    · simp only [hS.isSet, ite_true]
      refine (choose_none_good (fun hd v => and_ok (hS.2.2.2.2 n (by omega) v) (test v) (hd v)) hex).imp
        fun R e => e ▸ fits
  | @chooseSets _ _ ρ' δ' x s p hχ hδ _ _ hex hfin ihs ihp =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .choose x S p) _
    refine ((ihs n hn σ).bind fun S hS => hS.force hn (by omega)).bind fun S ⟨Q, dQ, l, e, hl⟩ => ?_
    subst e
    simp only [dQ, D.memSet] at hex hfin
    -- What `den` takes: χ's choice of an enumeration of a set that satisfies `p`.
    have dC : den δ' (.bind .choose x s p) = .set fun a => ∃ l, χ (fun v => ∃ P, Q P ∧
        (den (δ'.bind x (.set P)) p).holds ∧ Enum v P) = .set l ∧ a ∈ l := by
      simp only [den, dQ, hδ]
    obtain ⟨P', q', h', l', e', -, hl'⟩ := hχ (fun v => ∃ P, Q P ∧ (den (δ'.bind x (.set P)) p).holds ∧ Enum v P)
      (let ⟨P, q, h⟩ := hex; let ⟨v, hv⟩ := hfin P q; ⟨v, P, q, h, hv⟩)
    have fits : ∀ u P, Atoms χ w j u P → (∀ a, P a ↔ P' a) → Fits χ w j k .set (den δ' (.bind .choose x s p)) u :=
      fun u P hA hP => ⟨_, dC, hA.congr fun a => by rw [hP, e', ← hl']; simp⟩
    unfold Ctx.binder
    simp only
    rw [tie_O]
    refine (filterM_split (Φ := fun u c => ∀ P, Atoms χ w j u P → Q P →
        (c = true ↔ (den (δ'.bind x (.set P)) p).holds)) fun u hu => ?_).bind fun r ⟨h1, h2⟩ => ?_
    · obtain ⟨P0, h0, q0⟩ := hl.1 u hu
      have t := fun P hP hq => asBool_good (ihp j k (Below.refl j k) P u (by rw [dQ]; exact hq) hP rfl rfl n hn σ)
      exact fun kn => let ⟨c, e, _⟩ := t P0 h0 q0 kn; ⟨c, e, fun P hP hq => (t P hP hq).ok e⟩
    -- The sets kept are those that satisfy `p`, `P'`'s among them.
    have kept : ∀ u ∈ r, ∃ P0, Atoms χ w j u P0 ∧ Q P0 ∧ (den (δ'.bind x (.set P0)) p).holds := fun u hu =>
      let ⟨hu, hΦ⟩ := h1 u hu; let ⟨P0, h0, q0⟩ := hl.1 u hu; ⟨P0, h0, q0, (hΦ P0 h0 q0).1 rfl⟩
    have keeps : ∀ P u, Q P → (den (δ'.bind x (.set P)) p).holds → u ∈ l → Atoms χ w j u P → u ∈ r :=
      fun P u q h hu hA => (h2 u hu).resolve_right fun hf => absurd ((hf P hA q).2 h) (by simp)
    obtain ⟨u', hu', hA'⟩ := hl.2 P' q'
    have hr' := keeps P' u' q' h' hu' hA'
    cases r with
    | nil => cases hr'
    | cons z rest =>
    simp only [Oracle.classical]
    split
    case isFalse => exact Good.unknown
    rename_i hc
    refine Good.pure ?_
    by_cases hg : (z :: rest).all Val.ground = true
    · have hg' : ∀ u ∈ z :: rest, u.ground := fun u hu => List.all_eq_true.1 hg u hu
      -- With nothing kept unevaluated, χ chooses among enumerations as `den` does.
      have ep : (fun v => ∃ u ∈ z :: rest, v.feq u = true) =
          fun v => ∃ P, Q P ∧ (den (δ'.bind x (.set P)) p).holds ∧ Enum v P := by
        funext v
        apply propext
        constructor
        · rintro ⟨u, hu, e⟩
          obtain ⟨P0, h0, q0, p0⟩ := kept u hu
          obtain ⟨lu, rfl, hau, hlu⟩ := h0.enum (hg' u hu)
          obtain ⟨lv, rfl, hv⟩ := (feq_set_atoms hau v).1 e
          exact ⟨P0, q0, p0, lv, rfl, fun a ha => hau a ((hv a).1 ha), fun a => (hv a).trans (hlu a)⟩
        · rintro ⟨P, q, hp, lv, rfl, hav, hlv⟩
          obtain ⟨u, hu, hA⟩ := hl.2 P q
          have hur := keeps P u q hp hu hA
          obtain ⟨lu, rfl, hau, hlu⟩ := hA.enum (hg' _ hur)
          exact ⟨_, hur, (feq_set_atoms hau _).2 ⟨lv, rfl, fun a => (hlv a).trans (hlu a).symm⟩⟩
      rw [ep, e']
      obtain ⟨lu', rfl, hau', hlu'⟩ := hA'.enum (hg' _ hr')
      cases hfind : (z :: rest).find? (Val.feq (.set l')) with
      | none =>
        exact absurd ((feq_set_atoms hau' _).2 ⟨l', rfl, fun a => (hl' a).trans (hlu' a).symm⟩)
          (by simpa using List.find?_eq_none.1 hfind _ hr')
      | some u =>
        have hu := List.mem_of_find?_eq_some hfind
        obtain ⟨P0, h0, -, -⟩ := kept u hu
        obtain ⟨lu, rfl, hau, hlu⟩ := h0.enum (hg' u hu)
        obtain ⟨_, e1, hm⟩ := (feq_set_atoms hau _).1 (List.find?_some hfind)
        cases e1
        exact fits _ P0 h0 fun a => (hlu a).symm.trans ((hm a).symm.trans (hl' a))
    · -- Else one set satisfies `p`: the one `P'` fits.
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons _ _ => simp [hg] at hc
      subst hrest
      have hz : u' = z := List.mem_singleton.1 hr'
      subst hz
      have : ((List.find? (Val.feq (χ fun v => ∃ u ∈ [u'], v.feq u = true)) [u']).getD u') = u' := by
        cases h : List.find? (Val.feq (χ fun v => ∃ u ∈ [u'], v.feq u = true)) [u'] with
        | none => rfl
        | some u => exact List.mem_singleton.1 (List.mem_of_find?_eq_some h)
      rw [this]
      exact fits u' P' hA' fun _ => Iff.rfl
  | @litSets _ _ ρ' δ' ts hl hne _ ih =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    refine strictOp_good (by decide) (fun t ht => ih t ht n hn σ) (fun _ _ h => h.force hn (by omega)) fun vs hz => ?_
    obtain ⟨t0, ts0, rfl⟩ : ∃ t0 ts0, ts = t0 :: ts0 := match ts, hne with | t0 :: ts0, _ => ⟨t0, ts0, rfl⟩
    have dlit : den δ' (.op "{}" (t0 :: ts0)) = .sets fun P => D.set P ∈ dens δ' (t0 :: ts0) := by
      obtain ⟨u, -, P0, d0, -⟩ := hz.left t0 (.head _)
      simp only [den, dens, d0]; rfl
    refine (sets_mkSet n (by omega) ⟨fun u hu => ?_, fun P hP => ?_⟩).imp fun R ⟨z, e, hz'⟩ => ⟨_, dlit, z, e, hz'⟩
    · obtain ⟨t, ht, P, d, hA⟩ := hz.right u hu
      exact ⟨P, hA, by rw [dens_eq]; exact List.mem_map.2 ⟨t, ht, d⟩⟩
    · rw [dens_eq] at hP
      obtain ⟨t, ht, d⟩ := List.mem_map.1 hP
      obtain ⟨u, hu, P', d', hA⟩ := hz.left t ht
      rw [d', D.set.injEq] at d
      exact ⟨u, hu, d ▸ hA⟩
  | @cupSets _ _ ρ' δ' a b hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n hn σ) (ihb n hn σ) (fun _ h => h.force hn (by omega)) (fun _ h => h.force hn (by omega))
      fun A B ⟨Q, dQ, x, e1, hx⟩ ⟨Q', dQ', y, e2, hy⟩ => by
        subst e1 e2
        rw [strict_two _ (by decide) (by decide) (by decide)]
        simp only [Ctx.strict2]
        exact (sets_mkSet n (by omega) (hx.append hy)).imp fun R ⟨z, e, hz⟩ => ⟨_, by simp only [den, dQ, dQ'], z, e, hz⟩
  | @capSets _ _ ρ' δ' a b hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n hn σ) (ihb n hn σ) (fun _ h => h.force hn (by omega)) (fun _ h => h.force hn (by omega))
      fun A B ⟨Q, dQ, x, e1, hx⟩ ⟨Q', dQ', y, e2, hy⟩ => by
        subst e1 e2
        rw [strict_two _ (by decide) (by decide) (by decide)]
        simp only [Ctx.strict2]
        exact (sets_filter n (by omega) hx (R := Q') fun u P hA _ => sets_mem_good n (by omega) hA hy).imp
          fun R ⟨z, e, hz⟩ => ⟨_, by simp only [den, dQ, dQ'], z, e, hz⟩
  | @diffSets _ _ ρ' δ' a b hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n hn σ) (ihb n hn σ) (fun _ h => h.force hn (by omega)) (fun _ h => h.force hn (by omega))
      fun A B ⟨Q, dQ, x, e1, hx⟩ ⟨Q', dQ', y, e2, hy⟩ => by
        subst e1 e2
        rw [strict_two _ (by decide) (by decide) (by decide)]
        simp only [Ctx.strict2, Val.isSet, Bool.not_true, Bool.false_eq_true, ite_false]
        exact (sets_filter n (by omega) hx (R := fun P => ¬ Q' P) fun u P hA _ =>
          (sets_mem_good n (by omega) hA hy).map fun c hc => by cases c <;> simp_all).imp
          fun R ⟨z, e, hz⟩ => ⟨_, by simp only [den, dQ, dQ'], z, e, hz⟩
  | @filterSets _ _ ρ' δ' x s p _ _ ihs ihp =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .filter x S p) _
    refine ((ihs n hn σ).bind fun S hS => hS.force hn (by omega)).bind fun S ⟨Q, dQ, l, e, hl⟩ => ?_
    subst e
    unfold Ctx.binder
    simp only
    exact (sets_filter n (by omega) hl fun u P hP hq => asBool_good (ihp j k (Below.refl j k) P u (by rw [dQ]; exact hq) hP rfl rfl n hn σ)).imp
      fun R ⟨z, e, hz⟩ => ⟨_, by simp only [den, dQ], z, e, hz⟩
  | @mapSets _ _ ρ' δ' x s e _ hne _ ihs ihe =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .map x S e) _
    refine (set_arg_good (ihs n hn σ)).bind fun S ⟨⟨P, dP, hS⟩, _hc⟩ => ?_
    unfold Ctx.binder
    simp only
    cases S with
    | set l =>
      have hl := hS.2.2.2.1 l rfl
      simp only [asSet, pure_bind]
      refine (mapM_good (Φ := fun u R => Holds χ w j k (δ'.bind x (.atom u)) .set e R)
        fun u hu => ihe u (by rw [dP]; exact (hl u).1 hu) n hn σ).bind fun vs hz => ?_
      obtain ⟨u0, hu0⟩ := hne
      simp only [dP, D.mem] at hu0
      obtain ⟨_, -, P0, d0, -⟩ := hz.left u0 ((hl u0).2 hu0)
      have dimg : den δ' (.bind .map x s e) =
          .sets fun Q => ∃ u, P u ∧ den (δ'.bind x (.atom u)) e = .set Q := by
        have : den δ' (.bind .map x s e) =
            D.image (fun u => (den δ' s).mem u) fun u => den (δ'.bind x (.atom u)) e := by simp only [den]
        rw [this, D.image, if_pos ⟨u0, by rw [dP]; exact hu0, P0, d0⟩]
        simp only [dP, D.mem]
      refine (sets_mkSet n (by omega) ⟨fun R hR => ?_, fun Q ⟨u, hu, d⟩ => ?_⟩).imp
        fun R ⟨z, e', hz'⟩ => ⟨_, dimg, z, e', hz'⟩
      · obtain ⟨u, hu, Q, d, hA⟩ := hz.right R hR
        exact ⟨Q, hA, u, (hl u).1 hu, d⟩
      · obtain ⟨R, hR, Q', d', hA⟩ := hz.left u ((hl u).2 hu)
        rw [d', D.set.injEq] at d
        exact ⟨R, hR, d ▸ hA⟩
    | lazy s' =>
      simp only [asSet, hS.2.1 _ rfl, Bool.false_eq_true, ite_false]
      exact Good.unknown
    | _ => exact absurd hS.isSet (by simp [Val.isSet])
  | @memSets _ _ ρ' δ' a b hl _ _ iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n hn σ) (ihb n hn σ) (fun _ h => h.force hn (by omega)) (fun _ h => h.force hn (by omega))
      fun A B ⟨P, dP, hA⟩ ⟨Q, dQ, l, e, hl'⟩ => by
        subst e
        rw [strict_two _ (by decide) (by decide) (by decide)]
        simp only [Ctx.strict2]
        exact (sets_mem_good n (by omega) hA hl').map fun c hc => ⟨c, rfl, by simp [den, dP, dQ, D.holds]; exact hc, _, rfl⟩
  | @allSets _ _ ρ' δ' x s p _ _ ihs ihp =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .all x S p) _
    refine ((ihs n hn σ).bind fun S hS => hS.force hn (by omega)).bind fun S ⟨Q, dQ, l, e, hl⟩ => ?_
    subst e
    unfold Ctx.binder
    simp only
    exact (sets_all_good n hl fun u P hP hq => asBool_good (ihp j k (Below.refl j k) P u (by rw [dQ]; exact hq) hP rfl rfl n hn σ)).map
      fun b hb => ⟨b, rfl, by simp only [den, dQ]; exact hb, _, rfl⟩
  | @exSets _ _ ρ' δ' x s p _ _ ihs ihp =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    have hn := Nat.le_of_lt hnN
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .ex x S p) _
    refine ((ihs n hn σ).bind fun S hS => hS.force hn (by omega)).bind fun S ⟨Q, dQ, l, e, hl⟩ => ?_
    subst e
    unfold Ctx.binder Ctx.any
    simp only
    have h := sets_all_good n hl (R := fun P => ¬ (den (δ'.bind x (.set P)) p).holds)
      (p := fun u => (! ·) <$> (sem (.classical χ) w n σ ((x, .val u) :: ρ') p >>= asBool)) fun u P hP hq =>
      (asBool_good (ihp j k (Below.refl j k) P u (by rw [dQ]; exact hq) hP rfl rfl n hn σ)).map
        (Ψ := fun c => c = true ↔ ¬ (den (δ'.bind x (.set P)) p).holds) fun b hb => by cases b <;> simp_all
    refine (h.map (Ψ := fun b => b = true ↔ ∃ P, Q P ∧ (den (δ'.bind x (.set P)) p).holds)
      fun b hb => ?_).map fun b hb => ⟨b, rfl, by simp only [den, dQ]; exact hb, _, rfl⟩
    cases b
    · simp only [Bool.not_false, true_iff]
      exact Classical.byContradiction fun hne => by
        simp only [Bool.false_eq_true, false_iff] at hb
        exact hb fun P hq hp => hne ⟨P, hq, hp⟩
    · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_exists, not_and]
      exact hb.1 rfl
  | @ite _ _ ρ' δ' p a b κ hl _ _ _ ihp iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ ρ' "IF" [p, a, b]) _
    rw [op_if _ (hl.lookup n)]
    refine (asBool_good (ihp n (by omega) σ)).bind fun c hc => ?_
    cases c
    · have h : ¬ (den δ' p).holds := by simpa using hc
      have e : den δ' (.op "IF" [p, a, b]) = den δ' b := by simp only [den]; exact if_neg h
      exact (ihb h n (by omega) σ).imp fun R hR => (Holds.congr e).2 hR
    · have h : (den δ' p).holds := hc.1 rfl
      have e : den δ' (.op "IF" [p, a, b]) = den δ' a := by simp only [den]; exact if_pos h
      exact (iha h n (by omega) σ).imp fun R hR => (Holds.congr e).2 hR
  | @recfcn _ _ ρ' δ' x s e κ _ hκ hG he ihs _ =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .recfcn x S e) _
    refine (set_arg_good (ihs n (by omega) σ)).bind fun S ⟨⟨P, dP, hS⟩, hc⟩ => ?_
    unfold Ctx.binder
    simp only [hS.isSet, ite_true]
    -- The function, its domain and its values as `den` gives them.
    have hP : ∀ v, (den δ' s).mem v ↔ P v := fun v => by rw [dP]; rfl
    have hS' : Atoms χ w j S fun v => (den δ' s).mem v := hS.congr fun v => (hP v).symm
    have hfix := D.fix_spec (P := fun v => (den δ' s).mem v)
      (body := fun F v => den ((δ'.bind "$self" F).bind x (.atom v)) e) hG
    have hn : ∀ l, S = .set l → l.Nodup := fun l e => by
      subst e; exact nodup_atoms hc fun u hu => hS.2.2.1 u ((hS.2.2.2.1 _ rfl u).1 hu)
    -- Its body at each level and depth below, with the function as claimed there.
    refine Good.pure (recfcn_fits hκ (fun v hv => hS'.2.2.1 v hv) hS' hn fun j' k' hb F hF hFe i hi a ha => ?_)
    subst hFe
    have hb' : Below j' k' j k := by rcases hb with ⟨rfl, h⟩ | h; exact .inl ⟨rfl, by omega⟩; exact .inr h
    rw [hfix a ha]
    rcases hb with ⟨hj', hk'⟩ | ⟨hj', hk'⟩
    · rw [hj'] at hF hb' ⊢
      exact ihk k' hk' (he j k' hb' _ a hF ha) i hi σ
    · exact ihj j' hj' k' hk' (he j' k' hb' _ a hF ha) i hi σ
  | arith hl ho _ _ hv iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    obtain ⟨v, dv⟩ := hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [op_strict _ (hl.lookup n) (by simp [special])]
      exact strictOp2_good (by decide) (iha n (by omega) σ) (ihb n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) (fun _ h => h.force (by omega) (by omega))
        fun A B ⟨_, dA⟩ ⟨_, dB⟩ => by
          rw [strict_two _ (by decide) (by decide) (by decide)]
          have dv' := dv
          simp [den, dA, dB, D.intOps] at dv'
          cases A <;> cases B <;> simp at dv'
          rw [strict2_arith _ (by decide) rfl]
          simp only [D.arith] at dv'
          first
          | exact Good.pure ⟨rfl, by rw [dv, ← dv']⟩
          | split <;> rename_i h <;> (try simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              beq_iff_eq, bne_iff_ne, ne_eq] at h)
            · rw [ite_eq_left (by omega)] at dv'
              exact Good.pure ⟨rfl, by rw [dv, ← dv']⟩
            · rw [ite_eq_right (by omega)] at dv'
              cases dv'
  | neg hl _ hv iha =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    obtain ⟨v, dv⟩ := hv
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp1_good (by decide) (iha n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) fun A ⟨_, dA⟩ => by
      rw [strict_one _ (by decide) (by decide) (by decide)]
      have dv' := dv
      simp [den, dA] at dv'
      cases A <;> simp at dv'
      exact Good.pure ⟨rfl, by rw [dv, dv']⟩
  | @less _ _ ρ' δ' o a b hl ho _ _ ha hb iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    obtain ⟨i, di⟩ := ha
    obtain ⟨j, dj⟩ := hb
    have hd := den_int (o := o) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; simp only [D.intOps]; rcases ho with h | h | h | h <;> simp [h]) di dj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;>
    · rw [op_strict _ (hl.lookup n) (by simp [special])]
      exact strictOp2_good (by decide) (iha n (by omega) σ) (ihb n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) (fun _ h => h.force (by omega) (by omega))
        fun A B ⟨_, dA⟩ ⟨_, dB⟩ => by
          rw [di, D.atom.injEq] at dA
          rw [dj, D.atom.injEq] at dB
          subst dA dB
          rw [strict_two _ (by decide) (by decide) (by decide)]
          exact Good.pure ⟨_, rfl, by simp [hd, D.arith, D.holds], _, hd⟩
  | range hl _ _ ha hb iha ihb =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    obtain ⟨i, di⟩ := ha
    obtain ⟨j, dj⟩ := hb
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n (by omega) σ) (ihb n (by omega) σ) (fun _ h => h.force (by omega) (by omega)) (fun _ h => h.force (by omega) (by omega))
      fun A B ⟨_, dA⟩ ⟨_, dB⟩ => by
        rw [di, D.atom.injEq] at dA
        rw [dj, D.atom.injEq] at dB
        subst dA dB
        rw [strict_two _ (by decide) (by decide) (by decide)]
        show Good (if j - i ≥ limit then (unknown "a range too large to enumerate" : M Val)
          else pure (Val.set ((List.range (j - i + 1).toNat).map fun (k : Nat) => .int (i + k)))) _
        split
        · exact Good.unknown
        · refine Good.pure ⟨fun v => ∃ k, v = .int k ∧ i ≤ k ∧ k ≤ j, by simp [den, di, dj, D.arith, D.intOps],
            atoms_set ?_ fun v => ?_⟩
          · rintro _ ⟨k, rfl, -⟩; rfl
          · simp only [List.mem_map, List.mem_range]
            constructor
            · rintro ⟨k, hk, rfl⟩; exact ⟨_, rfl, by omega, by omega⟩
            · rintro ⟨k, rfl, h1, h2⟩; exact ⟨(k - i).toNat, by omega, by simp; omega⟩
  | @filter _ _ ρ' δ' x s p _ hp ihs ihp =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .filter x S p) _
    refine (set_arg_good (ihs n (by omega) σ)).bind fun S ⟨⟨P, dP, hS⟩, _hc⟩ => ?_
    have test : ∀ v, P v → ∀ i ≤ k, ∀ σ', Good ((tie (.classical χ) w i).ev σ' ((x, .val v) :: ρ') p >>= asBool)
        (· = true ↔ (den (δ'.bind x (.atom v)) p).holds) := fun v hv i hi σ' =>
      asBool_good (ihp v (by rw [dP]; exact hv) i hi σ')
    -- Membership below `j`, one level down.
    have deep : ∀ v, P v → ∀ i < j, ∀ σ', Good ((tie (.classical χ) w i).ev σ' ((x, .val v) :: ρ') p >>= asBool)
        (· = true ↔ (den (δ'.bind x (.atom v)) p).holds) := fun v hv i hi σ' =>
      asBool_good (ihj (j - 1) (by omega) (j - 1) (Nat.le_refl _)
        ((hp v (by rw [dP]; exact hv)).mono (Below.down j k (by omega))) i (by omega) σ')
    unfold Ctx.binder
    simp only
    split
    · rename_i l _
      have hl := hS.2.2.2.1 l rfl
      refine (filterM_good fun v hv => test v ((hl v).1 hv) n (by omega) σ).bind fun r hr => ?_
      exact (atoms_mkSet (P := fun v => P v ∧ (den (δ'.bind x (.atom v)) p).holds)
        (fun v h => hS.2.2.1 v h.1) fun v => by rw [hr, hl]).imp
        fun R hR => ⟨_, by simp only [den, dP, D.mem], hR⟩
    · simp only [hS.isSet, ite_true]
      exact Good.pure ⟨_, by simp only [den, dP, D.mem], atoms_filter hS fun v hv i hi => deep v hv i hi σ⟩
  | @map _ _ ρ' δ' x s e _ _ ihs ihe =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .map x S e) _
    refine (set_arg_good (ihs n (by omega) σ)).bind fun S ⟨⟨P, dP, hS⟩, _hc⟩ => ?_
    unfold Ctx.binder
    simp only
    cases S with
    | set l =>
      have hl := hS.2.2.2.1 l rfl
      simp only [asSet, pure_bind]
      refine (mapM_good (Φ := fun u R => Holds χ w j k (δ'.bind x (.atom u)) .atom e R)
        fun u hu => ihe u (by rw [dP]; exact (hl u).1 hu) n (by omega) σ).bind fun vs hz => ?_
      have h1 := hz.left
      have h2 := hz.right
      have key : ∀ v, v ∈ vs ↔ ∃ u, P u ∧ den (δ'.bind x (.atom u)) e = .atom v := fun v =>
        ⟨fun hv => by obtain ⟨u, hu, -, d⟩ := h2 v hv; exact ⟨u, (hl u).1 hu, d⟩,
         fun ⟨u, hu, d⟩ => by
          obtain ⟨b, hb, -, d'⟩ := h1 u ((hl u).2 hu)
          rw [d', D.atom.injEq] at d
          exact d ▸ hb⟩
      have dimg : den δ' (.bind .map x s e) = .set fun v => ∃ u, P u ∧ den (δ'.bind x (.atom u)) e = .atom v := by
        simp only [den, dP, D.mem]
        exact D.image_atoms fun u hu => let ⟨b, _, _, d⟩ := h1 u ((hl u).2 hu); ⟨b, d⟩
      exact (atoms_mkSet (fun v h => by obtain ⟨u, -, a, -⟩ := h2 v ((key v).2 h); exact a)
        fun v => key v).imp fun R hR => ⟨_, dimg, hR⟩
    | lazy s' =>
      simp only [asSet, hS.2.1 _ rfl, Bool.false_eq_true, ite_false]
      exact Good.unknown
    | _ => exact absurd hS.isSet (by simp [Val.isSet])
  | @all _ _ ρ' δ' x s p _ _ ihs ihp =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .all x S p) _
    refine (set_arg_good (ihs n (by omega) σ)).bind fun S ⟨⟨P, dP, hS⟩, _hc⟩ => ?_
    unfold Ctx.binder
    simp only
    exact (all_good n (by omega) hS fun v hv => asBool_good (ihp v (by rw [dP]; exact hv) n (by omega) σ)).map
      fun b hb => ⟨b, rfl, by simp only [den, dP, D.mem]; exact hb, _, rfl⟩
  | @ex _ _ ρ' δ' x s p _ _ ihs ihp =>
    fragcase
    refine sem_good fun n hnN σ => ?_
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .ex x S p) _
    refine (set_arg_good (ihs n (by omega) σ)).bind fun S ⟨⟨P, dP, hS⟩, _hc⟩ => ?_
    unfold Ctx.binder Ctx.any
    simp only
    have h := all_good n (by omega) hS (Q := fun v => ¬ (den (δ'.bind x (.atom v)) p).holds)
      (p := fun v => (! ·) <$> (sem (.classical χ) w n σ ((x, .val v) :: ρ') p >>= asBool)) fun v hv =>
      (asBool_good (ihp v (by rw [dP]; exact hv) n (by omega) σ)).map
        (Ψ := fun c => c = true ↔ ¬ (den (δ'.bind x (.atom v)) p).holds) fun b hb => by cases b <;> simp_all
    refine (h.map (Ψ := fun b => b = true ↔ ∃ v, P v ∧ (den (δ'.bind x (.atom v)) p).holds)
      fun b hb => ?_).map fun b hb => ⟨b, rfl, by simp only [den, dP, D.mem]; exact hb, _, rfl⟩
    cases b
    · simp only [Bool.not_false, true_iff]
      exact Classical.byContradiction fun hn => by
        simp only [Bool.false_eq_true, false_iff] at hb
        exact hb fun v hv hp => hn ⟨v, hv, hp⟩
    · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_exists, not_and]
      exact hb.1 rfl

/-- The fragment's theorem: an expression of the fragment at `(j, k)`,
`k ≤ j`, at each depth up to `k`, is `unknown` or has a value as its
denotation says at `(j, k)`. By induction on the level, then the depth,
then the expression. -/
theorem Frag.sound : ∀ {j k}, k ≤ j → Sound χ w j k := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ihj =>
    intro k
    induction k using Nat.strongRecOn with
    | _ k ihk =>
      intro hkj ρ δ κ e h
      exact Frag.sound_step hkj (fun j' hj' k' hk' => ihj j' hj' hk') (fun k' hk' => ihk k' hk' (by omega)) h rfl rfl

/-- The theorem at every depth, for an expression of the fragment at
every level. -/
theorem Frag.good {ρ δ κ e} (h : ∀ N, Frag χ w N N ρ δ κ e) (n σ) :
    Good (sem (.classical χ) w n σ ρ e) fun R => ∀ N, Fits χ w N N κ (den δ e) R := fun k => by
  obtain ⟨R, e, hR⟩ := Frag.sound (Nat.le_refl n) (h n) n (Nat.le_refl _) σ k
  refine ⟨R, e, fun N => ?_⟩
  rcases Nat.le_total N n with hN | hN
  · exact Fits.mono (Below.diag hN) hR
  · exact (Frag.sound (Nat.le_refl N) (h N) n hN σ).ok e

/-- Where it answers, a Boolean of the fragment answers its denotation:
so over two environments whose names denote alike (one `δ`), the same
atoms and sets with the same members however they are written, it
answers alike. -/
theorem Frag.twins {δ ρ₁ ρ₂ p} (h₁ : ∀ N, Frag χ w N N ρ₁ δ .bool p) (h₂ : ∀ N, Frag χ w N N ρ₂ δ .bool p)
    {n₁ n₂ σ₁ σ₂ R₁ R₂}
    (e₁ : sem (.classical χ) w n₁ σ₁ ρ₁ p = .ok R₁) (e₂ : sem (.classical χ) w n₂ σ₂ ρ₂ p = .ok R₂) :
    R₁ = R₂ := by
  obtain ⟨b₁, rfl, hb₁, -⟩ := (Frag.sound (Nat.le_refl _) (h₁ n₁) n₁ (Nat.le_refl _) σ₁).ok e₁
  obtain ⟨b₂, rfl, hb₂, -⟩ := (Frag.sound (Nat.le_refl _) (h₂ n₂) n₂ (Nat.le_refl _) σ₂).ok e₂
  rw [← hb₂] at hb₁
  rw [Bool.eq_iff_iff.2 hb₁]

/-! ## An example: a recursive function -/

/-- `f[x \in {0, 1}] == IF x = 0 THEN 7 ELSE f[x - 1]`'s body, as the
parser gives it. -/
def exBody : Expr :=
  .letIn "f" [] (.name "$self") (.op "IF" [.op "=" [.name "x", .int 0], .int 7,
    .op "app" [.name "f", .op "-" [.name "x", .int 1]]])

/-- `f[x \in {0, 1}] == IF x = 0 THEN 7 ELSE f[x - 1]`. -/
def exF : Expr := .bind .recfcn "x" (.op "{}" [.int 0, .int 1]) exBody

theorem den_exSet (δ : DEnv) :
    den δ (.op "{}" [.int 0, .int 1]) = .set fun v => v = .int 0 ∨ v = .int 1 := by
  simp only [den, dens]
  rw [D.lit_atoms (by simp)]
  simp

/-- The body with `f` a function `G` on `P`, at `m`. -/
theorem den_exBody (δ : DEnv) (P G) (m : Int) :
    den ((δ.bind "$self" (.fcn P G)).bind "x" (.atom (.int m))) exBody =
      if m = 0 then .atom (.int 7) else G (.int (m - 1)) := by
  by_cases hm : m = 0 <;> simp [exBody, den, DEnv.bind, D.eqv, D.holds, D.intOps, D.arith, hm]

/-- The premise of `Frag.recfcn` holds: `7` at both solves the body. -/
theorem exF_solved (δ : DEnv) : ∃ G : Val → D, ∀ v, (den δ (.op "{}" [.int 0, .int 1])).mem v →
    G v = den ((δ.bind "$self" (.fcn (fun v => (den δ (.op "{}" [.int 0, .int 1])).mem v) G)).bind "x"
      (.atom v)) exBody := by
  refine ⟨fun _ => .atom (.int 7), fun v hv => ?_⟩
  simp only [den_exSet, D.mem] at hv ⊢
  rcases hv with rfl | rfl <;> rw [den_exBody] <;> simp

/-- So its denotation is `7` at both. -/
theorem den_exF_app (δ : DEnv) {m : Int} (hm : m = 0 ∨ m = 1) : den δ (.op "app" [exF, .int m]) = .atom (.int 7) := by
  have hfix := D.fix_spec (P := fun v => (den δ (.op "{}" [.int 0, .int 1])).mem v)
    (body := fun F v => den ((δ.bind "$self" F).bind "x" (.atom v)) exBody) (exF_solved δ)
  simp only [den_exSet, D.mem] at hfix
  have h0 := hfix (.int 0) (.inl rfl)
  rw [den_exBody] at h0
  simp only [ite_true] at h0
  have h1 := hfix (.int 1) (.inr rfl)
  rw [den_exBody] at h1
  rw [if_neg (by decide), show (1 - 1 : Int) = 0 from rfl] at h1
  simp only [den, exF, den_exSet]
  rcases hm with rfl | rfl
  · exact h0
  · exact h1.trans h0

/-- The names `exF` uses as builtins. -/
def exBuiltins (w : World) : Prop := ∀ o ∈ ["{}", "=", "IF", "app", "-"], w.defs.lookup o = none

/-- `exF` is in the fragment at every depth, from the empty environment. -/
theorem exF_frag {δ} (hw : exBuiltins w) (j k) : Frag χ w j k [] δ (.fcn .atom) exF := by
  have bi : ∀ {ρ : Env} {o}, o ∈ ["{}", "=", "IF", "app", "-"] → ρ.lookup o = none → Builtin w ρ o :=
    fun ho hρ => ⟨hρ, hw _ ho⟩
  refine .recfcn (.lit (bi (by simp) rfl) fun t ht => ?_) trivial (exF_solved δ) fun j' k' _ F v hF hv => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact .int _
  simp only [den_exSet, D.mem] at hv
  have va : v.atom := by rcases hv with rfl | rfl <;> rfl
  refine .letIn (.ite (bi (by simp) (by simp)) (.eq (κ := .atom) (bi (by simp) (by simp))
    (.val (V := v) rfl ⟨va, by simp [DEnv.bind]⟩) (.int 0)) (fun _ => .int 7) fun hne => ?_)
  have hv1 : v = .int 1 := hv.resolve_left fun h => hne (by subst h; simp [den, DEnv.bind, D.eqv, D.holds])
  subst hv1
  have hself : Frag χ w j' k' [("x", .val (.int 1)), ("$self", .val F)]
      ((δ.bind "$self" (den δ exF)).bind "x" (.atom (.int 1))) (.fcn .atom) (.name "$self") :=
    .val (V := F) rfl hF
  refine .app (bi (by simp) (by simp)) (.defn rfl hself (by simp only [DEnv.bind, if_pos]; rfl))
    (.arith (bi (by simp) (by simp)) (by simp) (.val (V := .int 1) rfl ⟨rfl, by simp [DEnv.bind]⟩) (.int 1)
      ⟨.int 0, by simp [den, DEnv.bind, D.intOps, D.arith]⟩)
    ⟨.int 0, by simp [den, DEnv.bind, D.intOps, D.arith], ?_⟩
  simp [den, DEnv.bind, den_exSet, D.mem]

/-- So `f[1]` is never `undef`: at any depth it is `unknown` or `7`. -/
theorem exF_one {δ : DEnv} (hw : exBuiltins w) (n σ) :
    Good (sem (.classical χ) w n σ [] (.op "app" [exF, .int 1])) (· = .int 7) := by
  refine (Frag.good (δ := δ) (fun N => .app ⟨rfl, hw _ (by simp)⟩ (exF_frag hw N N) (.int 1)
    ⟨.int 1, rfl, by simp [den, exF, den_exSet, D.mem]⟩) n σ).imp fun R hR => ?_
  obtain ⟨-, d⟩ := hR 0
  rw [den_exF_app δ (.inr rfl), D.atom.injEq] at d
  exact d.symm


/-! ## An example: a recursive function to sets -/

/-- `f[x \in {0, 1}] == IF x = 0 THEN {} ELSE f[x - 1] \cup {x}`'s body,
as the parser gives it. -/
def exGBody : Expr :=
  .letIn "f" [] (.name "$self") (.op "IF" [.op "=" [.name "x", .int 0], .op "{}" [],
    .op "\\cup" [.op "app" [.name "f", .op "-" [.name "x", .int 1]], .op "{}" [.name "x"]]])

/-- `f[x \in {0, 1}] == IF x = 0 THEN {} ELSE f[x - 1] \cup {x}`. -/
def exG : Expr := .bind .recfcn "x" (.op "{}" [.int 0, .int 1]) exGBody

/-- The body at `0`: the empty set. -/
theorem den_exGBody_zero (δ : DEnv) (P G) :
    den ((δ.bind "$self" (.fcn P G)).bind "x" (.atom (.int 0))) exGBody = .set fun _ => False := by
  simp [exGBody, den, dens, DEnv.bind, D.eqv, D.holds, D.lit]

/-- The body at `m ≠ 0`, `f` a function `G` on `P` with a set at `m - 1`. -/
theorem den_exGBody_succ (δ : DEnv) (P G) {m : Int} (hm : m ≠ 0) {Q} (hQ : G (.int (m - 1)) = .set Q) :
    den ((δ.bind "$self" (.fcn P G)).bind "x" (.atom (.int m))) exGBody = .set fun v => Q v ∨ v = .int m := by
  simp [exGBody, den, dens, DEnv.bind, D.eqv, D.holds, D.intOps, D.arith, hm, hQ, D.lit, D.mem]

open Classical in
/-- The premise of `Frag.recfcn` holds: `{}` at `0` and `{1}` at `1` solve
the body. -/
theorem exG_solved (δ : DEnv) : ∃ G : Val → D, ∀ v, (den δ (.op "{}" [.int 0, .int 1])).mem v →
    G v = den ((δ.bind "$self" (.fcn (fun v => (den δ (.op "{}" [.int 0, .int 1])).mem v) G)).bind "x"
      (.atom v)) exGBody := by
  refine ⟨fun v => if v = .int 0 then .set fun _ => False else .set fun u => u = .int 1, fun v hv => ?_⟩
  simp only [den_exSet, D.mem] at hv
  rcases hv with rfl | rfl
  · rw [den_exGBody_zero]; simp
  · rw [den_exGBody_succ _ _ _ (by decide) (Q := fun _ => False) (by simp)]
    simp

/-- So its denotation at `1` is `{1}`. -/
theorem den_exG_app (δ : DEnv) : den δ (.op "app" [exG, .int 1]) = .set fun v => False ∨ v = .int 1 := by
  have hfix := D.fix_spec (P := fun v => (den δ (.op "{}" [.int 0, .int 1])).mem v)
    (body := fun F v => den ((δ.bind "$self" F).bind "x" (.atom v)) exGBody) (exG_solved δ)
  simp only [den_exSet, D.mem] at hfix
  have h0 := hfix (.int 0) (.inl rfl)
  rw [den_exGBody_zero] at h0
  have h1 := hfix (.int 1) (.inr rfl)
  rw [den_exGBody_succ _ _ _ (by decide) (show D.fix _ _ (.int (1 - 1)) = D.set fun _ => False from h0)] at h1
  simp only [den, exG, den_exSet]
  exact h1

/-- The names `exG` uses as builtins. -/
def exGBuiltins (w : World) : Prop := ∀ o ∈ ["{}", "=", "IF", "app", "-", "\\cup"], w.defs.lookup o = none

/-- `exG` is in the fragment at every level and depth, from the empty
environment. -/
theorem exG_frag {δ} (hw : exGBuiltins w) (j k) : Frag χ w j k [] δ (.fcn .set) exG := by
  have bi : ∀ {ρ : Env} {o}, o ∈ ["{}", "=", "IF", "app", "-", "\\cup"] → ρ.lookup o = none → Builtin w ρ o :=
    fun ho hρ => ⟨hρ, hw _ ho⟩
  refine .recfcn (.lit (bi (by simp) rfl) fun t ht => ?_) trivial (exG_solved δ) fun j' k' _ F v hF hv => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact .int _
  simp only [den_exSet, D.mem] at hv
  have va : v.atom := by rcases hv with rfl | rfl <;> rfl
  refine .letIn (.ite (bi (by simp) (by simp)) (.eq (κ := .atom) (bi (by simp) (by simp))
    (.val (V := v) rfl ⟨va, by simp [DEnv.bind]⟩) (.int 0)) (fun _ => .lit (bi (by simp) (by simp))
      fun t ht => by cases ht) fun hne => ?_)
  have hv1 : v = .int 1 := hv.resolve_left fun h => hne (by subst h; simp [den, DEnv.bind, D.eqv, D.holds])
  subst hv1
  have hself : Frag χ w j' k' [("x", .val (.int 1)), ("$self", .val F)]
      ((δ.bind "$self" (den δ exG)).bind "x" (.atom (.int 1))) (.fcn .set) (.name "$self") :=
    .val (V := F) rfl hF
  refine .cup (bi (by simp) (by simp))
    (.app (bi (by simp) (by simp)) (.defn rfl hself (by simp only [DEnv.bind, if_pos]; rfl))
      (.arith (bi (by simp) (by simp)) (by simp) (.val (V := .int 1) rfl ⟨rfl, by simp [DEnv.bind]⟩) (.int 1)
        ⟨.int 0, by simp [den, DEnv.bind, D.intOps, D.arith]⟩)
      ⟨.int 0, by simp [den, DEnv.bind, D.intOps, D.arith], ?_⟩)
    (.lit (bi (by simp) (by simp)) fun t ht => ?_)
  · simp [den, DEnv.bind, den_exSet, D.mem]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    exact .val (V := .int 1) rfl ⟨rfl, by simp [DEnv.bind]⟩

/-- So `f[1]` is never `undef`: at any depth it is `unknown` or a set
whose only member is `1`, membership in it answering so at every depth. -/
theorem exG_one {δ : DEnv} (hw : exGBuiltins w) (n σ) :
    Good (sem (.classical χ) w n σ [] (.op "app" [exG, .int 1])) fun R => ∀ N, Atoms χ w N R (· = .int 1) := by
  refine (Frag.good (δ := δ) (fun N => .app ⟨rfl, hw _ (by simp)⟩ (exG_frag hw N N) (.int 1)
    ⟨.int 1, rfl, by simp [den, exG, den_exSet, D.mem]⟩) n σ).imp fun R hR N => ?_
  obtain ⟨P, d, hA⟩ := hR N
  rw [den_exG_app δ, D.set.injEq] at d
  subst d
  exact hA.congr fun v => by simp

/-! ## An example: an operator as an argument -/

/-- A module defining `Apply(F, x) == F(x)`. -/
def applyW : World := { defs := [("Apply", .op ["F", "x"] (.op "F" [.name "x"]) [])] }

/-- `Apply(LAMBDA y : y + 1, 2)`. -/
def exApply : Expr := .op "Apply" [.lambda ["y"] (.op "+" [.name "y", .int 1]), .int 2]

/-- Its names and operators as they denote: `x` and `y` are `2`, `F` and
`Apply` give `3`. -/
def applyδ : DEnv where
  val x := if x = "x" ∨ x = "y" then .atom (.int 2) else .prop False
  op o _ := if o = "F" ∨ o = "Apply" then .atom (.int 3) else .prop False
  choose _ := .int 0

/-- `exApply` is in the fragment: the `LAMBDA` passed for `F`, `F(x)` a call. -/
theorem exApply_frag (j k) : Frag χ applyW j k [] applyδ .atom exApply := by
  have hx : Frag χ applyW j k [("F", .op ["y"] (.op "+" [.name "y", .int 1]) []), ("x", .expr (.int 2) [])]
      applyδ .atom (.name "x") := .defn (δ' := applyδ) rfl (.int 2) rfl
  refine .call (δ' := applyδ) rfl rfl (.call (δ' := applyδ) rfl rfl (.arith ⟨rfl, rfl⟩ (by simp) (.defn (δ' := applyδ) rfl hx rfl)
    (.int 1) ⟨.int 3, rfl⟩) rfl) rfl

/-- So `Apply(LAMBDA y : y + 1, 2)` is never `undef`: at any depth it is
`unknown` or `3`. -/
theorem exApply_three (n σ) : Good (sem (.classical χ) applyW n σ [] exApply) (· = .int 3) :=
  (Frag.good (fun N => exApply_frag N N) n σ).imp fun R hR => by
    obtain ⟨-, d⟩ := hR 0
    have : den applyδ exApply = .atom (.int 3) := rfl
    rw [this, D.atom.injEq] at d
    exact d.symm

end

end Ref
