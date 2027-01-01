"""Each mutant is manyan-sem with a plausible bug; tests/ref must catch each.

A mutant is a change to lean/; it is built, and survives if every case
of tests/ref/cases and tests/ref/models still prints what it should, and
every expression of tests/ref/prints and of the specs still reads back. A
mutant the proofs reject (an error in another file than the one changed)
is caught by them; one that breaks its own file is a bad mutant. A
mutant's text may be a list, each part changed alike.
The source is restored after each. Arguments keep only the mutants whose
names hold one of them, MUTANTS_SINCE=REF only those of the lean/ files that
differ from REF, MUTANTS_SHARD=I/N every Nth from the Ith (I from 0 to N-1), and MUTANTS_COUNT=1
only prints how many that leaves.
Exits 1 if one survives."""
import os, pathlib, re, subprocess, sys
root = pathlib.Path(__file__).resolve().parent.parent
L = str(root / 'lean')
T = str(root / 'tests' / 'ref')
R = str(root / '.lake' / 'build' / 'bin' / 'manyan-sem')

MUTANTS = [
    ("the chunks of the names after a long definition start one name late", 'Manyanlib/Ref/Proof.lean',
     '(List.range ((n + c - 1) / c)).map (· * c)', '(List.range ((n + c - 1) / c)).map (· * c + 1)'),
    ("a kernel check of ten times the budget", 'Manyanlib/Ref/Proof.lean',
     'def checkBudget : Nat := 600000', 'def checkBudget : Nat := 6000000'),
    ("a LET operator that is a set not one in a module: kinds of the module's definitions alone", 'Manyanlib/Ref/Spec/Decide.lean',
     'let sets (Ss : List _root_.String) := (all.filter fun', 'let sets (Ss : List _root_.String) := (defs.filter fun'),
    ("a record's field of a function kept unevaluated read only at depth 0", 'Manyanlib/Ref/Spec/LazyRep.lean',
     ['  | .record fs => fs.all (fun fe => lazyB? θ O R d fe.2) && core? θ O R a',
      '  obtain ⟨cfs, ca⟩ := ht'],
     ['  | .record fs => fs.all (fun fe => lazyB? θ O R d fe.2) && core? θ O R a && d == 0',
      '  obtain ⟨⟨cfs, ca⟩, -⟩ := ht']),
    ("a function literal applied, with a function kept unevaluated as its value, read only at depth 0", 'Manyanlib/Ref/Spec/LazyRep.lean',
     ['lazyB? θ O R d b && core? θ O R a\n  | _ => false',
      '  obtain ⟨⟨⟨⟨cs, hx⟩, hxR⟩, hb⟩, ca⟩ := ht\n'],
     ['lazyB? θ O R d b && core? θ O R a && d == 0\n  | _ => false',
      '  obtain ⟨⟨⟨⟨⟨cs, hx⟩, hxR⟩, hb⟩, ca⟩, -⟩ := ht\n']),
    ("`e = e` read of a function literal only, not of a tuple or a record", 'Manyanlib/Ref/Spec/LazyRep.lean',
     '  | .op "<<>>" _ => true\n  | .record _ => true\n  | _ => false', '  | _ => false'),
    ("each definition's LETs named from the same place, so two definitions' LETs of one name share it", 'Manyanlib/Ref/Spec/UniqModule.lean',
     'q.2.2.uniqAt m.uniqBound id q.1', 'q.2.2.uniqAt m.uniqBound id ""'),
    ("a line that says its subject is not of the fragment kept where the model answers unknown", 'Manyanlib/Ref/Spec/Report.lean',
     '|| line.endsWith " is not of the fragment" then', 'then'),
    ("the proof route not run on the module with each LET its own name", 'Manyanlib/Ref/Spec/Report.lean',
     '(uniqInvariant m cfg md hmd hxe).getD', '(none : Option _root_.String).getD'),
    ("a recursive function over Nat applied at x - 0", 'Manyanlib/Ref/Sem.lean',
     'y == x && 1 ≤ k && k ≤ c', 'y == x && 0 ≤ k && k ≤ c'),
    ("a recursive function over Nat applied further back than its guard's bound", 'Manyanlib/Ref/Sem.lean',
     'y == x && 1 ≤ k && k ≤ c', 'y == x && 1 ≤ k'),
    ("IF x < c read as bound c + 1", 'Manyanlib/Ref/Sem.lean',
     '| .op "<" [.name y, .int k] => if y == x then some k else none', '| .op "<" [.name y, .int k] => if y == x then some (k + 1) else none'),
    ("IF x = 0 read as bound 2", 'Manyanlib/Ref/Sem.lean',
     'if y == x && k == 0 then some 1 else none', 'if y == x && k == 0 then some 2 else none'),
    ("unfold_defs' names joined by a comma, not split", 'Manyanlib/Ref/Proof.lean',
     '{" ".intercalate lemmas}', '{",".intercalate lemmas}'),
    ("unfold_defs' names not split at the space", 'Manyanlib/Ref/Proof.lean',
     '.splitOn \\" \\").toArray.mapM', '.splitOn \\"  \\").toArray.mapM'),
    ("unfold_defs' names read as one component, not parsed as dotted", 'Manyanlib/Ref/Proof.lean',
     'Lean.mkIdent n.toName', 'Lean.mkIdent (Lean.Name.mkSimple n)'),
    ("unfold_defs' first name dropped", 'Manyanlib/Ref/Proof.lean',
     '{" ".intercalate lemmas}', '{" ".intercalate lemmas.tail}'),
    ("the root's own name an instance's module uses of a standard module not renamed", 'Manyanlib/Ref/Check.lean',
     '  let m := m.renameOwn shadow\n', '  let m := m.renameOwn []\n'),
    ("the instance's substitutions not renamed with the root's names", 'Manyanlib/Ref/Check.lean',
     '(v, e.rename (userRen xs) i.params)', '(v, e)'),
    ("a configuration's name not renamed where the root's is", 'Manyanlib/Ref/Check.lean',
     'substs := cfg.substs.map fun (x, y) => (r x, r y) }', 'substs := cfg.substs.map fun (x, y) => (x, r y) }'),
    ("an assumption's own calls not read for the kinds of the operators it calls", 'Manyanlib/Ref/Spec/Decide.lean',
     'm.assumes.flatMap namesIn) ++\n      m.assumes.map fun a => ("$assume", [], a)\n', 'm.assumes.flatMap namesIn)\n'),
    ("a parameter passed a set-valued lambda not read as a set", 'Manyanlib/Ref/Spec/Decide.lean',
     "fixpoint (fun Ss => sets Ss ++ setParams) (defs.length + 1) []", "fixpoint (fun Ss => sets Ss) (defs.length + 1) []"),
    ("a parameter passed a set-valued lambda not read as one that may be", 'Manyanlib/Ref/Spec/Decide.lean',
     "| .lambda _ b => !core? { params := fun _ => [] } (vis named c) [] b && setE?",
     "| .lambda _ b => false && setE?"),
    ("a parameter passed a lambda read as one that may be set-valued where the lambda is Core", 'Manyanlib/Ref/Spec/Decide.lean',
     "| .lambda _ b => !core? { params := fun _ => [] } (vis named c) [] b && setE?",
     "| .lambda _ b => setE?"),
    ("ENABLED of an action in the fragment where an operator is recursive", 'Manyanlib/Ref/Spec/Decide.lean',
     "  defs.all (fun q => !recsOf defs q.1) &&\n", ""),
    ("ENABLED of an action in the fragment where a function a claim reads is recursive", 'Manyanlib/Ref/Spec/Decide.lean',
     "  reached.all fun q => (subs q.2.2).all fun | .bind .recfcn .. => false | _ => true",
     "  true"),
    ("a recursive function no claim reads kept as a set where ENABLED is of the fragment", 'Manyanlib/Ref/Spec/Decide.lean',
     "(θ.fcns q.1 || !θ.flat && match", "(θ.fcns q.1 || match"),
    ("a definition the configuration replaces kept in the module as written", 'Manyanlib/Ref/Check.lean',
     '{ m with defs := m.defs.filter keep, instances', '{ m with defs := m.defs, instances'),
    ("an instance after a dropped definition not moved up", 'Manyanlib/Ref/Check.lean',
     'instances := m.instances.map fun i => { i with after := shift i.after },\n           declAt := m.declAt.map fun (x, k) => (x, shift k) }\n\n/-- The modules as written',
     'instances := m.instances,\n           declAt := m.declAt.map fun (x, k) => (x, shift k) }\n\n/-- The modules as written'),
    ("a conjunction's parts not checked", 'Manyanlib/Ref/Check.lean',
     '| .and f g => f.boxes ++ g.boxes', '| .and _ _ => []'),
    ("a temporal conjunct folded to FALSE taken as the initial predicate", 'Manyanlib/Ref/Check.lean',
     'if t && g matches .ff then none else Ltl.initPart g', 'Ltl.initPart g'),
    ("an initial predicate checked at each state", 'Manyanlib/Ref/Check.lean',
     '| (p, ρ, .init), (none, t, 1) |', '| (p, ρ, .init), (_, t, _) |'),
    ("SF read as WF", 'Manyanlib/Ref/Check.lean',
     '| .op "SF_" [v, a] => pure (or (eventually (always (leaf',
     '| .op "SF_" [v, a] => pure (or (always (eventually (leaf'),
    ("WF read as <>[] in place of []<>", 'Manyanlib/Ref/Check.lean',
     '| .op "WF_" [v, a] => pure (always (eventually (or (leaf',
     '| .op "WF_" [v, a] => pure (eventually (always (or (leaf'),
    ("enumeration guesses an undecided condition false", 'Manyanlib/Ref/Gen.lean',
     '| .error (.unknown _) => pure none', '| .error (.unknown _) => pure (some false)'),
    ("enumeration takes one branch of an undecided IF", 'Manyanlib/Ref/Gen.lean',
     '| none => pure ((← go t ρ a) ++ (← go t ρ b))', '| none => go t ρ a'),
    ("enumeration skips CASE's OTHER where no guard is decided", 'Manyanlib/Ref/Gen.lean',
     'if guards.contains (some true) then', 'if guards.any (· != some false) then'),
    ("A \\cdot B's second action enumerated from the current state, not the one the first leaves", 'Manyanlib/Ref/Gen.lean',
     'fun m => go (some m) t ρ b', 'fun m => go (some s) t ρ b'),
    ("A \\cdot B's states `A` leaves open given the current state's values", 'Manyanlib/Ref/Gen.lean',
     'fillStates g.c (some s) false (← go (some s) [] ρ a)', 'fillStates g.c (some s) true (← go (some s) [] ρ a)'),
    ("A \\cdot B's second action checked from the current state, not the one the first leaves", 'Manyanlib/Ref/Check.lean',
     'c.ev (.mk t (some u) false) ρ b >>= asBool else pure false', 'c.ev (.mk s (some u) false) ρ b >>= asBool else pure false'),
    ("A \\cdot B checked as B \\cdot A", 'Manyanlib/Ref/Check.lean',
     'def cdotBy (c : Ctx) (s u : State) (ρ : Env) (a b : Expr) : M Bool := do\n  let ts ← genStates c (some s) ρ a',
     'def cdotBy (c : Ctx) (s u : State) (ρ : Env) (b a : Expr) : M Bool := do\n  let ts ← genStates c (some s) ρ a'),
    ("A \\cdot B taken to hold where some state `A` allows is found, whatever `B` says", 'Manyanlib/Ref/Check.lean',
     'c.ev (.mk t (some u) false) ρ b >>= asBool else pure false', 'pure true else pure false'),
    ("a set kept unevaluated at an unfinished state", 'Manyanlib/Ref/Sem.lean',
     'c.whole σ "a set or function kept unevaluated where the next state is not complete yet" fun σ => pure (.lazy (l σ))',
     'pure (.lazy (l σ))'),
    ("(ENABLED A)' read in the current state", 'Manyanlib/Ref/Sem.lean',
     '| some t => c.ev (.mk t none false) ρ (.op "ENABLED" [e])', '| some _ => c.ev (.mk σ.cur none false) ρ (.op "ENABLED" [e])'),
    ("set sizes compared without each element apart from the others", 'Manyanlib/Ref/Sem.lean',
     'if ← apart x then (! ·) <$> apart y else pure true', '(! ·) <$> apart y'),
    ("sets of the same size taken to differ", 'Manyanlib/Ref/Sem.lean',
     'if x.length == y.length || !(x.all Val.ground && y.all Val.ground) then pure true',
     'if !(x.all Val.ground && y.all Val.ground) then pure true'),
    ("a call of an operator whose body names a recursive one taken as of constant level", 'Manyanlib/Ref/Sem.lean',
     ' d &&\n        !(namesIn d).any (loops? c.w.defs)', ' d'),
    ("a recursive function's pattern parts bound outside its own name", 'Manyanlib/Ref/Parse.lean',
     'let (x, s, e) := product .recfcn bs body; .bind .recfcn x s (.letIn f [] (.name "$self") e)',
     'over .recfcn (.letIn f [] (.name "$self") body)'),
    ("an operator argument's operands swapped", 'Manyanlib/Ref/Parse.lean',
     '.op o [.name "$a", .name "$b"]', '.op o [.name "$b", .name "$a"]'),
    ("a subexpression's >> read as its first part", 'Manyanlib/Ref/Parse.lean',
     'else if c == ">>" then some 2', 'else if c == ">>" then some 1'),
    ("!(a) of a binder binding none of its names", 'Manyanlib/Ref/Parse.lean',
     'go (ps ++ boundNames (groupsOf gs)) ctx body cs', 'go ps ctx body cs'),
    ("a LET's definition selected without those before it", 'Manyanlib/Ref/Parse.lean',
     'go (ps ++ qs) (ctx ++ ds.take i) d cs', 'go (ps ++ qs) ctx d cs'),
    ("a LET's body selected without its definitions", 'Manyanlib/Ref/Parse.lean',
     'go ps (ctx ++ ds) b cs', 'go ps ctx b cs'),
    ("a label selected without the LETs around it", 'Manyanlib/Ref/Parse.lean',
     'findLabel l vars (ctx ++ ds) b', 'findLabel l vars ctx b'),
    ("CASE's OTHER arm its value first", 'Manyanlib/Ref/Parse.lean',
     '.op "$arm" [.op "$none" [], o]', '.op "$arm" [o, .op "$none" []]'),
    ("a binder's !1 its last set", 'Manyanlib/Ref/Parse.lean',
     '| .op "$bind" (_ :: .op "$groups" gs :: _) => (groupsOf gs).map (·.2)',
     '| .op "$bind" (_ :: .op "$groups" gs :: _) => ((groupsOf gs).map (·.2)).reverse'),
    ("EXCEPT of a function kept unevaluated: the new value at every key", 'Manyanlib/Ref/Sem.lean',
     '.name "$v", .op "app" [.name "$f", .name x]]', '.name "$v", .name "$v"]'),
    ("EXCEPT of a function kept unevaluated: a key outside its domain applied", 'Manyanlib/Ref/Sem.lean',
     '      if !(← c.mem k S) then return f\n', ''),
    ("hexadecimal numerals read in base 10", 'Manyanlib/Ref/Parse.lean',
     "| 'h' => 16 | _ => 0", "| 'h' => 10 | _ => 0"),
    ("a variable a state does not give undefined", 'Manyanlib/Ref/Sem.lean',
     '      | none => unknown s!"the variable {x} in a state that does not give it"\n    | none => undef',
     '      | none => undef "no state"\n    | none => undef'),
    ("enumeration skips CASE's OTHER", 'Manyanlib/Ref/Gen.lean',
     '      | some o => go t ρ o\n', '      | some _ => guard ()\n'),
    ("enumeration takes one \\E witness", 'Manyanlib/Ref/Gen.lean',
     '(← asSet (← g.eval t ρ S)).flatMapM fun v =>', '((← asSet (← g.eval t ρ S)).take 1).flatMapM fun v =>'),
    ("enumeration ignores the [A]_v stutter", 'Manyanlib/Ref/Gen.lean',
     '| "[A]_", [a, v] => do pure ((← go t ρ a) ++ (← unchanged v))',
     '| "[A]_", [a, _] => go t ρ a'),
    ("ENABLED not enumerated", 'Manyanlib/Ref/Check.lean',
     'enabled := some (enabledAt (world .exec { w with states := none }))', 'enabled := none'),
    ("action constraints ignored", 'Manyanlib/Ref/Check.lean',
     '| some s => md.actionConstraints.allM (holds md.c s (some t) [] ·)', '| some _ => pure true'),
    ("-difftrace: a missing variable is undefined", 'Manyanlib/Ref/Trace.lean',
     '| none, some v => pure (x, v)', '| none, some _ => undef "missing"'),
    ("Stuttering line read as no lasso", 'Manyanlib/Ref/Trace.lean',
     'if l.endsWith ": Stuttering" then loopTo := some (states.size - 1); break',
     'if l.endsWith ": Stuttering" then break'),
    ("a trace's state fits by how its values are written", 'Manyanlib/Ref/Validate.lean',
     '    | some u => if u.enc == v.enc then pure true else md.c.eq u v', '    | some u => pure (u.enc == v.enc)'),
    ("the step back to the loop not checked", 'Main.lean',
     '| .ok false => return out ++ [s!"not a lasso {j + 1}"]', '| .ok false => out := out ++ [s!"loop {j + 1}"]'),
    ("logic strict again: FALSE /\\ Head(<<>>) = 1 undefined", 'Manyanlib/Ref/Sem.lean',
     'if o == "/\\\\" then allOf [x, y]', 'if o == "/\\\\" then (do pure ((← x) && (← y)))'),
    ("a Boolean TLA⁺ leaves open decided as an operand", 'Manyanlib/Ref/Sem.lean',
     '=> .error (.unknown s!"an operand that is a Boolean TLA⁺ leaves open ({why})")', '=> .error (.undefBool why)'),
    ("IF on a condition TLA⁺ leaves open undefined", 'Manyanlib/Ref/Sem.lean',
     ':= soft "a condition TLA⁺ leaves open" (r >>= asBool)', ':= (r >>= asBool)'),
    ("a string's domain from 0", 'Manyanlib/Ref/Sem.lean',
     '.int (Int.ofNat i + 1)', '.int (Int.ofNat i)'),
    ("a string unequal to every function", 'Manyanlib/Ref/Sem.lean',
     '  if strDiffers a b || modelApart a b then pure false else', '  if a.isFcn || b.isFcn || modelApart a b then pure false else'),
    ("a model value equal to a value of another kind", 'Manyanlib/Ref/Sem.lean',
     '  if strDiffers a b || modelApart a b then pure false else', '  if strDiffers a b then pure false else'),
    ("a model value a natural number", 'Manyanlib/Ref/Sem.lean',
     '| .int n => pure (n ≥ 0) | .model _ => pure false |', '| .int n => pure (n ≥ 0) | .model _ => pure true |'),
    ("any ALIAS read as the state", 'Main.lean',
     '    pure (vars.all fun v => fs.any fun (f, e) => f == v && e.same (.name v))', '    pure true'),
    ("LAMBDA for an operator constant taken as nullary", 'Manyanlib/Ref/Check.lean',
     '  | .lambda qs body, _ => (opParams qs.length, letsOf (qs.zip (opParams qs.length)) body)   -- `Op <- LAMBDA x : e`\n', ''),
    ("a string not a sequence for \\o", 'Manyanlib/Ref/Sem.lean',
     '    | .str a, .str b => pure (.str (a ++ b))\n', ''),
    ("enumeration not through an instance's parameter", 'Manyanlib/Ref/Gen.lean',
     '    | some (.op ps d ρ\') => if ps.length == args.length then var n (ps.zip (args.map (g.c.arg ρ)) ++ ρ\') d else none\n', ''),
    ("a fairness subscript's arguments taken as the action", 'Manyanlib/Ref/Parse.lean',
     '      if ← isSym "(" then\n        let _ ← next\n        let act ← expr', '      if false then\n        let _ ← next\n        let act ← expr'),
    ("a configuration's rows not told apart by their arguments", 'Manyanlib/Ref/Check.lean',
     '(ps.zip args).foldr (fun (p, a) g => Expr.op "/\\\\" [.op "=" [.name p, a], g]) (.bool true)', '.bool true'),
    ("modules inside a module not read", 'Manyanlib/Ref/Parse.lean',
     '        inner := inner ++ n :: ns.map within\n', '        inner := inner ++ ns.map within\n'),
    ("@' as @, its value in the current state", 'Manyanlib/Ref/Parse.lean',
     '(.except e updates.toList))) (atExpr v)', '(.except e updates.toList))) v'),
    ("in a nested EXCEPT, the outer @ read as the inner one", 'Manyanlib/Ref/Parse.lean',
     '.letIn "@e" [] (atExpr (path.foldl', '.letIn "@e" [] ((path.foldl'),
    ("ENABLED not given a value for a variable its action leaves alone", 'Manyanlib/Ref/Check.lean',
     'let ts ← fillStates c (some s) true raw', 'let ts ← fillStates c (some s) false raw'),
    ("<<a, b>> \\in S gives a and b each other's part", 'Manyanlib/Ref/Parse.lean',
     '| .name x => .letIn x [] (.op "app" [v, .int (i + 1)]) e', '| .name x => .letIn x [] (.op "app" [v, .int (xs.length - i)]) e'),
    ("a product's bounds named each the first part", 'Manyanlib/Ref/Parse.lean',
     'bindPat b p (.op "app" [.name "#t", .int (i + 1)]) e) body)', 'bindPat b p (.op "app" [.name "#t", .int 1]) e) body)'),
    ("<<a, b>> \\in S binds a tuple of another length", 'Manyanlib/Ref/Parse.lean',
     '| .ex | .choose | .filter => .op "/\\\\" [isTuple v xs.length, letPat p v body]',
     '| .ex | .choose | .filter => letPat p v body'),
    ("a ++ b defined as b ++ a", 'Manyanlib/Ref/Parse.lean',
     'return (o, [f, b], ← binding [f, b] expr)', 'return (o, [b, f], ← binding [f, b] expr)'),
    ("a module after the spec in its file read before the file beside it", 'Manyanlib/Load.lean',
     '  pure (files ++ after.filter fun n =>', '  pure (after ++ files.filter fun n =>'),
    ("a module inside the spec not seen from it", 'Manyanlib/Ref/Parse.lean',
     '        scope := ((n.name.splitOn "/").getLast!, n.name) :: scope\n', ''),
    ("a module inside a module inside the spec seen from it", 'Manyanlib/Ref/Parse.lean',
     'let mut m : Module := { name := path ++ name }', 'let mut m : Module := { name := name }'),
    ("x' = e given a value kept unevaluated", 'Manyanlib/Ref/Gen.lean',
     'if v.ground then pure [g.put t x v]', 'if true then pure [g.put t x v]'),
    ("UNCHANGED keeps only a tuple's first component", 'Manyanlib/Ref/Gen.lean',
     'List.flatten <$> vs.mapM (leaves n ρ)', 'List.flatten <$> (vs.take 1).mapM (leaves n ρ)'),
    ("x' \\subseteq S not enumerated", 'Manyanlib/Ref/Gen.lean',
     '| "\\\\subseteq", [l, S] => match g.target fuel ρ l with', '| "\\\\subseteq", [l, S] => match (none : Option String) with'),
    ("x' \\subseteq S given a subset out of order", 'Manyanlib/Ref/Gen.lean',
     'g.put t x (Val.set m).canon)', 'g.put t x (Val.set m))'),
    ("a state with a value kept unevaluated searched", 'Manyanlib/Ref/Check.lean',
     ['if !ts.all (State.plain md.c.w.vars) then unknown', 'if !(fsts ps).all (State.plain md.c.w.vars) then unknown'],
     ['if false then unknown', 'if false then unknown']),
    ("a rank rising along an edge of the tableau's product accepted", 'Manyanlib/Ref/Check.lean',
     'u < n && comp[u]! ≤ comp[v]! && (comp[u]! != comp[v]!', 'u < n && (comp[u]! != comp[v]!'),
    ("a component's blocking <> one an edge inside it fulfils", 'Manyanlib/Ref/Check.lean',
     'eventualities.find? (!fulfilled[k]!.contains ·)', 'eventualities.find? (fulfilled[k]!.contains ·)'),
    ("a <> put off and not left to the next step", 'Manyanlib/Ref/Check.lean',
     'next := (if w.next.any (fun j => ns[j]!.always? == some i) then w.next else insertSorted i w.next)',
     'next := w.next'),
    ("a primed name behind a LET not a target", 'Manyanlib/Ref/Gen.lean',
     '  | n + 1, ρ, .letIn x ps d body => target n ((x, if ps.isEmpty then .expr d ρ else .op ps d ρ) :: ρ) body\n', ''),
    ("LOCAL INSTANCE seen from a module extending it", 'Manyanlib/Ref/Check.lean',
     'i.name.isEmpty && (own || !i.isLocal)', 'i.name.isEmpty'),
    ("BagCardinality counting a copy more of each element", 'Manyanlib/Ref/Check.lean',
     'BagCardinality(B) == Cardinality(UNION {{<<e, i>> : i \\\\in 1..B[e]}', 'BagCardinality(B) == Cardinality(UNION {{<<e, i>> : i \\\\in 0..B[e]}'),
    ("a module's part D!p not defined", 'Manyanlib/Ref/Check.lean',
     'else (parts.filter (·.1 == d)).map (·.2)', 'else []'),
    ("an instance in a LET not the module's", 'Manyanlib/Ref/Parse.lean',
     '{ m with instances := m.instances ++ (← get).lifted.toList.map ({ · with after := m.defs.length }) }', 'm'),
    ("a module inside another without what the other has before it", 'Manyanlib/Ref/Parse.lean',
     '        let n := within n\n', ''),
    ("the tableau accepting a cycle that leaves a <> unfulfilled", 'Manyanlib/Ref/Check.lean',
     'cyclic[k]! && eventualities.all (fulfilled[k]!.contains ·)', 'cyclic[k]!'),
    ("the counterexample's loop one state late", 'Manyanlib/Ref/Check.lean',
     'pure (.lasso (run.map (nodes[·]!.1)) toK.length)', 'pure (.lasso (run.map (nodes[·]!.1)) (toK.length + 1))'),
    ("the counterexample's cycle without the edges fulfilling each <>", 'Manyanlib/Ref/Check.lean',
     'for (a, b) in needed do', 'for (a, b) in needed.take 0 do'),
    ("an operator out of scope accepted", 'Manyanlib/Ref/Check.lean',
     '  if check then checkScope mods m\n', ''),
    ("evaluation errors lose their state", 'Manyanlib/Ref/Graph.lean',
     '  | .error (.undef why) => undef s!"{why}, at state {k}"', '  | .error (.undef why) => undef why'),
    ("Permutations: one order only", 'Manyanlib/Ref/Sem.lean',
     '  | a :: l => (orders l).flatMap fun p => (List.range (p.length + 1)).map (p.insertIdx · a)',
     '  | a :: l => (orders l).map (a :: ·)'),
    ("SortSeq: order reversed", 'Manyanlib/Ref/Parse.lean',
     '.op "<" [.name "$i", .name "$j"]', '.op ">" [.name "$i", .name "$j"]'),
    ("SortSeq: ties not allowed", 'Manyanlib/Ref/Parse.lean',
     '.op "\\\\/" [ord (at_ "$i") (at_ "$j"), .op "=" [at_ "$i", at_ "$j"]]', 'ord (at_ "$i") (at_ "$j")'),
    ("outside: []P read as P true", 'Manyanlib/Ref/Check.lean',
     '| (p, ρ, .init), (none, t, 1) | (p, ρ, .state), (_, t, _) => do pure !(← holds c t none ρ p)',
     '| (p, ρ, .init), (none, t, 1) | (p, ρ, .state), (_, t, _) => holds c t none ρ p'),
    ("outside: [][A]_v never violated", 'Manyanlib/Ref/Check.lean',
     '  | (a, ρ, .step), (some s, t, _) => do pure !(← holds c s (some t) ρ a)', '  | (a, ρ, .step), (some s, t, _) => pure false'),
    ("the states in the constraints not checked against []P", 'Manyanlib/Ref/Check.lean',
     'then [] else insideOf levels', 'then [] else []'),
    ("ENABLED FALSE where the action leaves a variable open", 'Manyanlib/Ref/Check.lean',
     '  let _ ← fillStates c (some s) false raw\n', ''),
    ("an undefined name of constant level", 'Manyanlib/Ref/Sem.lean',
     '!c.w.vars.contains x && ["Nat", "Int", "STRING", "BOOLEAN"].contains x', '!c.w.vars.contains x'),
    ("named ASSUME not checked", 'Manyanlib/Ref/Parse.lean',
     'assumes := m.assumes ++ [.name x]', 'assumes := m.assumes'),
    ("UNCHANGED Op(a): arguments dropped", 'Manyanlib/Ref/Gen.lean',
     "if ps.length == args.length then leaves n (ps.zip (args.map (g.c.arg ρ)) ++ ρ') d else none",
     "leaves n ρ' d"),
    ("C <- [N] D: N's own definition kept", 'Manyanlib/Ref/Check.lean',
     '    if !over.contains (m.name, d) then (d, ps, e) else\n', '    if true then (d, ps, e) else\n'),
    ("LET I == INSTANCE N lifted under I itself", 'Manyanlib/Ref/Parse.lean',
     '        let i ← binding values (instanceP x ps)\n        let y := s!"{x}${(← get).module}${(← get).lets}"\n',
     '        let i ← binding values (instanceP x ps)\n        let y := x\n'),
    ("LOCAL definitions seen by the modules extending theirs", 'Manyanlib/Ref/Check.lean',
     '      let e := hideLocals (← flattenParts mods e over fuel check)\n', '      let e ← flattenParts mods e over fuel check\n'),
    ("a definition that uses itself, RECURSIVE not declaring it", 'Manyanlib/Ref/Parse.lean',
     'fun u => ((defined u).getD 0) > k then', 'fun u => ((defined u).getD 0) > k + 1 then'),
    ("LOCAL after a RECURSIVE: not LOCAL, as SANY", 'Manyanlib/Ref/Parse.lean',
     '      else if let .id x ← peek then m := { m with locals := m.locals ++ [x] }\n',
     '      else if let .id x ← peek then if !recursive.contains x then m := { m with locals := m.locals ++ [x] }\n'),
    ("I!x of a name some module has LOCAL: not undefined", 'Manyanlib/Ref/Check.lean',
     '!exported.any (fun p => p.1 == x) && !recLocal x then', '!exported.any (fun p => p.1 == x) && !mods.any (·.locals.contains x) then'),
    ("I!x of a module that exports nothing: not undefined", 'Manyanlib/Ref/Check.lean',
     '(!exported.isEmpty || mods.any (·.name == i.module)) &&', '!exported.isEmpty &&'),
    ("a name some module has LOCAL: not undefined", 'Manyanlib/Ref/Check.lean',
     'language.contains x || recLocal x\n', 'language.contains x || mods.any (·.locals.contains x)\n'),
    ("INSTANCE N WITH c <- e without a name: c one name for all", 'Manyanlib/Ref/Check.lean',
     '    else (if p.isEmpty then i.module else p) ++ "$" ++ x\n', '    else p ++ "$" ++ x\n'),
    ("LET instance: the names bound around it not passed", 'Manyanlib/Ref/Parse.lean',
     '        let caps := (sc.filter (!ps.contains ·)).eraseDups\n',
     '        let caps : List String := []\n'),
    ("$capture: M!D alone applied, though D has parameters", 'Manyanlib/Ref/Check.lean',
     '        if k == 0 then .op z caps else\n', '        if true then .op z caps else\n'),
    ("an instance's parameters named as those of the instances in its module", 'Manyanlib/Ref/Check.lean',
     '  let fresh := (List.range i.params.length).map (s!"#{p}{·}")', '  let fresh := (List.range i.params.length).map (s!"#{·}")'),
    ("Op <- F, F an operator: Op(a) the value of F, not F(a)", 'Manyanlib/Ref/Check.lean',
     '    (opParams k, .op y ((opParams k).map fun p => .letIn "#z" [] (.name p) (.name "#z")))', '    ([], .name y)'),
    ("an operator constant alone as an argument: its arity 0", 'Manyanlib/Ref/Check.lean',
     '.getD ((n.arities.lookup x).getD 0) with', '.getD 0 with'),
    ("THEOREM T == e defines nothing", 'Manyanlib/Ref/Parse.lean',
     '          m := m.define x [] (← expr)\n', '          let _ ← expr\n'),
    ("LET RECURSIVE: not lifted, so not in scope in itself", 'Manyanlib/Ref/Parse.lean',
     '        if recs.contains x then   -- a recursive definition', '        if false then   -- a recursive definition'),
    ("LET RECURSIVE: passed the others RECURSIVE declares, which hide them", 'Manyanlib/Ref/Parse.lean',
     'filter fun z => !ps.contains z && !recs.contains z).eraseDups', 'filter fun z => !ps.contains z).eraseDups'),
    ("a configuration's value: a name the module defines, that definition", 'Manyanlib/Ref/Check.lean',
     'Def.val (← c.ev .empty (modelValues [] e) e)', 'Def.val (← c.ev .empty (modelValues defs e) e)'),
    ("a configuration's F(a) = e: a name in e the module defines, that definition", 'Manyanlib/Ref/Check.lean',
     '    (f, Def.op ps body (modelValues [] body))', '    (f, Def.op ps body (modelValues defs body))'),
    ("evaluation 2000 deep, not 10000", 'Manyanlib/Ref/Check.lean',
     'def fuel : Nat := 10000', 'def fuel : Nat := 2000'),
    ("D <- K in a configuration, K a constant: nothing defines K", 'Manyanlib/Ref/Check.lean',
     'match (consts ++ ops ++ defs).lookup y with', 'match (ops ++ defs).lookup y with'),
    ("printing: a left operand that would read on unparenthesized", 'Manyanlib/Ref/Print.lean',
     'if (x.top ≤ hi && !same) || x.absorb ≤ hi then { s := x.paren } else x', 'if x.top ≤ hi && !same then { s := x.paren } else x'),
    ("printing: a + b + c as (a + b) + c", 'Manyanlib/Ref/Print.lean',
     'let same := assoc && match', 'let same := false && match'),
    ("printing: a right operand of the same precedence unparenthesized", 'Manyanlib/Ref/Print.lean',
     'if y.top ≤ hi then { s := y.paren } else y', 'if y.top < hi then { s := y.paren } else y'),
    ("operators whose precedence ranges overlap read left to right", 'Manyanlib/Ref/Parse.lean',
     'if conflicts l o then throw', 'if false then throw'),
    ("a theorem's statement read on into its proof's <1>1", 'Manyanlib/Ref/Parse.lean',
     'if o == "<" && (← peek 2) == .sym ">"', 'if false && (← peek 2) == .sym ">"'),
    ("any escape in a string", 'Manyanlib/Ref/Parse.lean',
     '| c => bad cs (col + 2) start out', '| c => str cs (c :: acc) (col + 2) start out --'),
    ("EXTENDS anywhere", 'Manyanlib/Ref/Parse.lean',
     'if t == .id "EXTENDS" && begun then throw', 'if false then throw'),
    ("LOCAL CONSTANT", 'Manyanlib/Ref/Parse.lean',
     'throw s!"LOCAL {k}: only a definition or an instance is local"', 'pure ()'),
    ("two submodules of one name", 'Manyanlib/Ref/Parse.lean',
     'if inner.any (·.name == n.name) then throw', 'if false then throw'),
    ("printing: a prefix operator's operand never parenthesized", 'Manyanlib/Ref/Print.lean',
     'if x.top ≤ hi || post then { s := x.paren } else x', 'x'),
    ("printing: ENABLED (A') as ENABLED A'", 'Manyanlib/Ref/Print.lean',
     '&& hi ≥ 15 | _ => false', '&& false | _ => false'),
    ("a prefix operator and an infix one whose ranges overlap read", 'Manyanlib/Ref/Parse.lean',
     'if l ≤ hi && lo ≤ h then', 'if false then'),
    ("ENABLED A' read", 'Manyanlib/Ref/Parse.lean',
     'if ["\'", "^+", "^*", "^#"].contains p && lo ≤ 15 && 15 ≤ hi then', 'if false then'),
    ("@ bound", 'Manyanlib/Ref/Parse.lean',
     'if gs.any (·.1.any fun p => (names p).any (· matches .name "@")) then', 'if false then'),
    ("a module without ====", 'Manyanlib/Ref/Parse.lean',
     '| .sym "end" => throw s!"{m.name} without its closing ===="', '| .sym "end" => break'),
    ("F(\\X) as F(LAMBDA a, b : a \\X b)", 'Manyanlib/Ref/Parse.lean',
     'if o != "\\\\X" && ((← peek 1)', 'if true && ((← peek 1)'),
    ("a bad string after the module read as an error", 'Manyanlib/Ref/Parse.lean',
     'do skip', 'do let _ ← next'),
    ("INSTANCE N WITH D <- e, D N's definition", 'Manyanlib/Ref/Check.lean',
     'if !ndcl.any (·.1 == q) then undef', 'if false then undef'),
    ("INSTANCE N with N's c, which the module does not have", 'Manyanlib/Ref/Check.lean',
     'if !(i.substs.any (·.1 == q)) && !sc.contains q && !i.params.contains q then', 'if false then'),
    ("I(p) == INSTANCE N with p defined already", 'Manyanlib/Ref/Check.lean',
     'if sc.contains p then undef', 'if false then undef'),
    ("a constant of a module not constant given a variable", 'Manyanlib/Ref/Check.lean',
     "if k == 'c' && l > 0 then undef", "if false then undef"),
    ("(x' + y)': a prime of an action", 'Manyanlib/Ref/Check.lean',
     '| "\'", [a] | "UNCHANGED", [a] => atMost 1 "an action" a; pure 2', '| "\'", [a] | "UNCHANGED", [a] => pure 2'),
    ("[] of an action", 'Manyanlib/Ref/Check.lean',
     'if ls.contains 2 then throw s!"{o} of an action, which is not a temporal formula (17.2)" else pure 3', 'pure 3'),
    ("an action and a temporal formula under one operator", 'Manyanlib/Ref/Check.lean',
     'if ls.contains 2 && ls.contains 3 then throw', 'if false then throw'),
    ("[][A]_v as [] of an action", 'Manyanlib/Ref/Check.lean',
     '| "[]", [.op "[A]_" [a, v]] | "<>", [.op "<<A>>_" [a, v]] =>', '| "[]", [.op "[A]_!" [a, v]] | "<>", [.op "<<A>>_" [a, v]] =>'),
    ("WF_v(A) of a primed v", 'Manyanlib/Ref/Check.lean',
     '| "WF_", [v, a] | "SF_", [v, a] => atMost 2 "a temporal formula" a; atMost 1 "an action as subscript" v; pure 3',
     '| "WF_", [v, a] | "SF_", [v, a] => atMost 2 "a temporal formula" a; pure 3'),
    ("a call's parameters of level 0, not their arguments'", 'Manyanlib/Ref/Check.lean',
     'let l ← levelOf defs vars [] (ps.zip ls) d', 'let l ← levelOf defs vars [] (ps.map (·, 0)) d'),
    ("a LET operator's parameters of level 0, not their arguments'", 'Manyanlib/Ref/Check.lean',
     'levelOf defs vars (locals.filter (·.1 != x)) (ps.zip ls ++ denv) d', 'levelOf defs vars (locals.filter (·.1 != x)) (ps.map (·, 0) ++ denv) d'),
    ("a variable given a primed expression", 'Manyanlib/Ref/Check.lean',
     "if k == 'v' && l > 1 then undef", "if false then undef"),
    ("printing: F(*x) opens a comment", 'Manyanlib/Ref/Print.lean',
     r"""let gap := if ['*', '+', '-', '/', '.', '\\'].any (a.startsWith ·.toString) then " " else "" """.strip(),
     'let gap := ""'),
    ("printing: a quote in a string unescaped", 'Manyanlib/Ref/Print.lean',
     r"""| '"' => "\\\"" """.strip(), r"""| '"' => "\"" """.strip()),
    ("printing: a suffix's operand that would read on unparenthesized", 'Manyanlib/Ref/Print.lean',
     'if x.top == 100 && x.absorb == 100 then x.s else x.paren', 'if x.top == 100 then x.s else x.paren'),
    ("printing: a CASE guard that would read on unparenthesized", 'Manyanlib/Ref/Print.lean',
     'pure ((← show_ p).shut, ← show_ a)', 'pure ((← show_ p).s, ← show_ a)'),
    ("a parameter named as a definition not named apart", 'Manyanlib/Ref/Check.lean',
     'if clash.isEmpty then (x, ps, e) else', 'if true then (x, ps, e) else'),
    ("a definition of an operator of the language renamed, not its uses", 'Manyanlib/Check.lean',
     '(if xs.contains x then new x else x, ps, r ps e)', '(if xs.contains x then new x else x, ps, e)'),
    ("STRING not of constant level", 'Manyanlib/Ref/Sem.lean',
     '!c.w.vars.contains x && ["Nat", "Int", "STRING", "BOOLEAN"].contains x', '!c.w.vars.contains x && ["Nat", "Int", "BOOLEAN"].contains x'),
    ("-+-> of a property: the CASE of its right side read as if its guards leave no value open at each step", 'Manyanlib/Ref/Check.lean',
     '| .error _ => toLtl md.c [] false e 0 (Graph.settledAt md.c g)', '| .error _ => toLtl md.c [] false e 0 Calm.assumed'),
    ("a recursive set that uses itself inside its predicate not cut", 'Manyanlib/Ref/Unfixed.lean',
     '!(ps.drop k).isEmpty && !back.isEmpty &&', '!(ps.drop k).isEmpty && false &&'),
    ("a recursive set that only grows not kept", 'Manyanlib/Ref/Unfixed.lean',
     '| .bind .filter y S p => unf? x (x ++ "!1") (x ++ "!2") y ps S p && back.all (· == x)', '| .bind .filter y S p => false'),
    ("a recursive set that comes back to itself through another operator kept", 'Manyanlib/Ref/Unfixed.lean',
     'back.all (· == x)', 'true'),
    ("a recursive set that uses itself through a helper taken as not using itself", 'Manyanlib/Ref/Unfixed.lean',
     '(lazyNames ρ d).filter fun y => reaches ρ x 32 [y]', '(lazyNames ρ d).filter fun y => y == x'),
    ("a function formed from elements, or a set's map, read as one that expands finitely", 'Manyanlib/Ref/Unfixed.lean',
     '| .bind .filter _ S b | .bind .map _ S b | .bind .fcn _ S b | .bind .recfcn _ S b => if lazySet ρ S then namesIn b else []',
     '| .bind .filter _ S b => if lazySet ρ S then namesIn b else []'),
    ("a set formed from the elements of a finite set read as one that may be kept unevaluated", 'Manyanlib/Ref/Unfixed.lean',
     'if lazySet ρ S then namesIn b else []', 'namesIn b'),
    ("a set that may be kept unevaluated not followed through the definitions that name it", 'Manyanlib/Ref/Unfixed.lean',
     'reaches ρ o 32 (namesIn S)', 'namesIn S |>.contains o'),
    ("a RECURSIVE operator with no fixed point shown answered unknown by undefined", 'Manyanlib/Ref/Check.lean',
     'unknown s!"RECURSIVE {(x.splitOn "$").head!}, whose fixed point', 'undef s!"RECURSIVE {(x.splitOn "$").head!}, whose fixed point'),
    ("an assumption that leaves elements out of a recursive set read as one that asks for them", 'Manyanlib/Ref/Unfixed.lean',
     '       else if o == "\\\\notin" then', '       else if o == "\\\\in" then'),
    ("an assumption that leaves elements out of a recursive set expanded to a depth of five only", 'Manyanlib/Ref/Spec/Report.lean',
     '(List.range 13).find? (fun k => core? θ O\' Rs (unfoldN', '(List.range 5).find? (fun k => core? θ O\' Rs (unfoldN'),
    ("an assumption that denies a claim of a recursive set expanded to a depth of five only", 'Manyanlib/Ref/Spec/Report.lean',
     '(List.range 13).find? (fun k => core? θ O\' Rs (unfoldA x (x ++ "!1") (x ++ "!2") y ps S\' p a\' k)', '(List.range 5).find? (fun k => core? θ O\' Rs (unfoldA x (x ++ "!1") (x ++ "!2") y ps S\' p a\' k)'),
    ("an assumption that denies a claim of a recursive set proved only where ref finds it TRUE", 'Manyanlib/Ref/Spec/Report.lean',
     'a >>= asBool matches .ok false then', 'a >>= asBool matches .ok true then'),
    ("an unbounded \\A over x = e whose body opens with /\\, not =>", 'Manyanlib/Ref/Sem.lean',
     '| .ex, x, .op "/\\\\" [m, p] | .choose, x, .op "/\\\\" [m, p] | .all, x, .op "=>" [m, p] =>',
     '| .ex, x, .op "/\\\\" [m, p] | .choose, x, .op "/\\\\" [m, p] | .all, x, .op "/\\\\" [m, p] =>'),
    ("an unbounded \\E x : x = e that holds of e whatever it is: its body read as FALSE", 'Manyanlib/Ref/Sem.lean',
     '| some (s, false) => some (s, false, .bool true)', '| some (s, false) => some (s, false, .bool false)'),
    ("an unbounded quantifier over x \\in S read as one over {S}, and x = e as one over e", 'Manyanlib/Ref/Sem.lean',
     '(if el then s else .op "{}" [s]) p', '(if el then .op "{}" [s] else s) p'),
    ("an invariant outside the fragment, that the model answers nothing of, reported as not of the fragment", 'Manyanlib/Ref/Spec/Report.lean',
     '      answeredOnly (noInvariant x) s!"invariant {x}" <|', '      answeredOnly none s!"invariant {x}" <|'),
    ("an instance's marked ENABLED of an atom of a property found never of the fragment (the proofs read it under a connective)", 'Manyanlib/Ref/Spec/Report.lean',
     '''              (fun a => !(valsOk? Rs a.2 && propAtomMOk? θ O' Rs m.vars defs a.2 a.1)) with
          | none =>
            let hu''', '''              (fun a => !(valsOk? Rs a.2 && propAtomMOk? θ O' Rs m.vars defs a.2 a.1 && false)) with
          | none =>
            let hu'''),
    ("an instance's marked ENABLED named by a definition read in the values the atom binds, not in none", 'Manyanlib/Ref/Spec/Verdict.lean',
     '    | none, some (xs, t) => markedAtom M ι κ defs [] xs t\n    | _, _ => atomIn M ι κ defs ρ (.name y)\n  | .op o args =>\n    if markedBelow',
     '    | none, some (xs, t) => markedAtom M ι κ defs ρ xs t\n    | _, _ => atomIn M ι κ defs ρ (.name y)\n  | .op o args =>\n    if markedBelow'),
    ("a name that is an instance's marked ENABLED through another name not followed", 'Manyanlib/Ref/Spec/Verdict.lean',
     "    | some ([], .name y') => nameMark defs k y'", "    | some ([], .name _) => none"),
    ("the second function of two that apply each other not read as a function", 'Manyanlib/Ref/Spec/Decide.lean',
     '{ θ0 with fcns := fun x => θ0.fcns x || good.any fun (A, B) => A.1 == x || B.1 == x }',
     '{ θ0 with fcns := fun x => θ0.fcns x || good.any fun (A, _) => A.1 == x }'),
    ("two functions that apply each other found where the first is named by the second, not the second by the first", 'Manyanlib/Ref/Spec/Decide.lean',
     '| some (_, f2) => f2 == B.1 && (fixLitOf? B.2.2).isSome', '| some (_, f2) => f2 == A.1 && (fixLitOf? B.2.2).isSome'),
    ("a module's definitions not read with a quantifier over all values written as its bounded form", 'Manyanlib/Check.lean',
     'pure (m.rewriteForms, cfg)', 'pure (m, cfg)'),
    ("an expression's quantifier over all values not written as its bounded form before it is evaluated", 'Main.lean',
     'answer (Val.show <$> evalE e.rewriteForms)', 'answer (Val.show <$> evalE e)'),
    ("a module's assumptions not read with a quantifier over all values written as its bounded form", 'Manyanlib/Ref/Spec/OnePoint.lean',
     'assumes := m.assumes.map Expr.rewriteForms', 'assumes := m.assumes'),
    ("an assumption written another way proved as written", 'Manyanlib/Ref/Spec/Report.lean',
     'if (m₀.assumes ++ mods₀.flatMap (·.assumes)).any (·.same a) then', 'if true then'),
    ("an invariant outside the fragment, which ref model answers nothing of, not said unknown", 'Manyanlib/Ref/Spec/Report.lean',
     'answeredOnly (noInvariant x) s!"invariant {x}" <|', 'answeredOnly none s!"invariant {x}" <|'),
    ("an instance's marked ENABLED under a bounded \\A read as under \\E", 'Manyanlib/Ref/Spec/Verdict.lean',
     "      | .all => M.bAll (semIn M ι κ defs ρ s m) B\n      | _ => M.bEx (semIn M ι κ defs ρ s m) B",
     "      | .all => M.bEx (semIn M ι κ defs ρ s m) B\n      | _ => M.bAll (semIn M ι κ defs ρ s m) B"),
    ("an instance's marked ENABLED under a quantifier read with the set evaluated in no values", 'Manyanlib/Ref/Spec/Verdict.lean',
     "      | .all => M.bAll (semIn M ι κ defs ρ s m) B\n      | _ => M.bEx (semIn M ι κ defs ρ s m) B",
     "      | .all => M.bAll (semIn M ι κ defs [] s m) B\n      | _ => M.bEx (semIn M ι κ defs [] s m) B"),
    ("an instance's marked ENABLED under a bounded \\E not read through the twin of its action", 'Manyanlib/Ref/Spec/Verdict.lean',
     "  | .all, s | .ex, s => !(s matches .name \"$any\")", "  | .all, s => !(s matches .name \"$any\")\n  | .ex, _ => false"),
    ("a definition whose body is a quantifier read as its body where a name of one that is ENABLED stands between", 'Manyanlib/Ref/Spec/VerdictQuant.lean',
     "  match nameMark defs defs.length y, defs.lookup y with\n  | none, some ([], .bind b x s body) =>",
     "  match nameMark defs defs.length y, defs.lookup y with\n  | _, some ([], .bind b x s body) =>"),
    ("a module not of the fragment whose model answer is unknown proved not", 'Manyanlib/Ref/Spec/Report.lean',
     '| .error (.unknown why) => [s!"unknown: {why}"]\n', '| .error (.unknown _) => [s!"not proved: {fragmentWhy m cfg w (some md)} is not of the fragment"]\n'),
]

def failing():
    bad = []
    os.chdir(T)
    for line in open('cases'):
        m, t, *u = line.split()
        out = f'{m}.{t}' + ''.join(u) + '.out'
        got = subprocess.run([R, 'trace', f'{m}.tla', f'{m}.cfg', t] + u, capture_output=True, text=True).stdout
        if got != open(out).read(): bad.append(f'{m} {t} {" ".join(u)}'.strip())
    for line in open('models'):
        m, *u = line.split()
        out = m + ''.join(u) + '.model.out'
        got = subprocess.run([R, 'model', f'{m}.tla', f'{m}.cfg'] + u, capture_output=True, text=True).stdout
        if got != open(out).read(): bad.append(f'model {m} {" ".join(u)}'.strip())
    proofs = ''.join(f'{m}\n' + subprocess.run([R, 'proof', f'{m}.tla', f'{m}.cfg'], capture_output=True, text=True).stdout
                     for m, *u in map(str.split, open('models')) if not u)
    if proofs != open('proofs.out').read(): bad.append('proofs')
    proofs = ''.join(f'{m} {t}\n' + subprocess.run([R, 'proof', f'{m}.tla', f'{m}.cfg', t], capture_output=True, text=True).stdout
                     for m, t, *u in map(str.split, open('cases')) if not u)
    if proofs != open('trace-proofs.out').read(): bad.append('trace proofs')
    for line in open('validates'):
        m, t = line.split()
        for c in ('validate', 'next'):
            got = subprocess.run([R, c, f'{m}.tla', f'{m}.cfg', t], capture_output=True, text=True)
            if got.stdout + got.stderr != open(f'{m}.{t}.{c}.out').read(): bad.append(f'{c} {m} {t}')
    proofs = ''.join(f'{m} {t}\n' + ''.join(subprocess.run([R, 'proof', f'-{c}', f'{m}.tla', f'{m}.cfg', t],
                                                          capture_output=True, text=True).stdout for c in ('validate', 'next'))
                     for m, t in map(str.split, open('validates')))
    if proofs != open('validate-proofs.out').read(): bad.append('validate proofs')
    # `manyan-sem prove` writes the committed file of each module of tests/prove
    for l in sorted(pathlib.Path(root, 'tests', 'prove').glob('*.lean')):
        t = l.with_suffix('.tla')
        if t.exists() and subprocess.run([R, 'prove', str(t)], capture_output=True, text=True).stdout != l.read_text(): bad.append(f'prove {t.stem}'); break
    got = subprocess.run([R], stdin=open('exprs'), capture_output=True, text=True).stdout
    if got != open('exprs.out').read(): bad.append('exprs')
    got = subprocess.run([R, 'proof', '-values'], stdin=open('exprs'), capture_output=True, text=True).stdout
    if got != open('exprs.proofs.out').read(): bad.append('exprs proofs')
    got = subprocess.run([R, 'print'], stdin=open('prints'), capture_output=True, text=True).stdout
    if got != open('prints.out').read(): bad.append('prints')
    if subprocess.run([R, 'print'] + specs, cwd=root, capture_output=True).returncode: bad.append('the specs read back')
    # the chunks of a long definition's checks (tests/prove/ChunkBig.tla), as the generator writes them
    got = subprocess.run([R, 'prove', 'tests/prove/ChunkBig.tla'], cwd=root, capture_output=True, text=True).stdout
    if got != open(root / 'tests/prove/ChunkBig.lean').read(): bad.append('prove ChunkBig')
    # SANY's own cases, slower: only for a mutant nothing else catches
    if not bad and subprocess.run(['python3', 'tests/ref_sany.py', R], cwd=root, capture_output=True).returncode:
        bad.append("SANY's parse cases")
    return bad

specs = subprocess.run(['git', 'ls-files', '*.tla', ':!tests/lint'], cwd=root, capture_output=True, text=True).stdout.split()
only = sys.argv[1:]
MUTANTS = [m for m in MUTANTS if not only or any(o in m[0] for o in only)]
since = os.environ.get('MUTANTS_SINCE')   # a ref: the mutants of the lean/ files changed since it
if since:
    changed = subprocess.run(['git', 'diff', '--name-only', since, '--', 'lean'], cwd=root, capture_output=True, text=True, check=True).stdout.split()
    MUTANTS = [m for m in MUTANTS if 'lean/' + m[1] in changed]
    print(f'{len(MUTANTS)} mutants of the lean/ files changed since {since}', file=sys.stderr, flush=True)
shard = os.environ.get('MUTANTS_SHARD')   # I/N: every Nth mutant from the Ith, a job of CI's matrix
if shard:
    i, n = map(int, shard.split('/'))
    if not 0 <= i < n: sys.exit(f'MUTANTS_SHARD={shard}: I runs from 0 to N-1, so N shards cover every mutant')
    MUTANTS = MUTANTS[i::n]

if os.environ.get('MUTANTS_COUNT'):   # how many this run would build, for CI's plan
    print(len(MUTANTS)); sys.exit(0)

# Every mutant applies, before any is built: a run that stops halfway leaves a mutant's ref.
MUTANTS = [(n, f, a, b) if isinstance(a, list) else (n, f, [a], [b]) for n, f, a, b in MUTANTS]
for name, f, a, b in MUTANTS:
    for x in a: assert open(os.path.join(L, f)).read().count(x) == 1, (name, x)

survived = 0
for name, f, a, b in MUTANTS:
    p = os.path.join(L, f)
    src = open(p).read()
    try:
        mutant = src
        for x, y in zip(a, b): mutant = mutant.replace(x, y)
        open(p, 'w').write(mutant)
        r = subprocess.run(['lake', 'build', 'manyan-sem', 'Manyanlib.Ref.Audit'], cwd=root, capture_output=True, text=True)
        if r.returncode != 0:
            # a theorem that no longer holds is a catch; an error in the mutated file, a bad mutant
            errors = re.findall(r'^error: (\S+?\.lean):', r.stdout + r.stderr, re.M)
            if errors and not any(e.endswith(f) for e in errors):
                print(f'{name}: the proofs ({", ".join(sorted(set(errors)))})', flush=True); continue
            print(f'{name}: does not build'); survived += 1; continue
        bad = failing()
        survived += not bad
        print(f'{name}: ' + (', '.join(bad) if bad else 'SURVIVED'), flush=True)
    finally:
        open(p, 'w').write(src)
subprocess.run(['lake', 'build', 'manyan-sem', 'Manyanlib.Ref.Audit'], cwd=root, capture_output=True)
print(f'{len(MUTANTS) - survived}/{len(MUTANTS)} mutants caught')
sys.exit(1 if survived else 0)
