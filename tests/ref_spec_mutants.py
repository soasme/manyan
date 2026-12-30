"""Each mutant is manyan-sem's trusted definition with a plausible bug.

What an expression, a module and a temporal formula mean (Spec/Logic.lean,
Den.lean, Instance.lean, and Spec/Temporal.lean) is what a reader
trusts: no test of manyan-sem runs it, only theorems speak of it. For each
mutant this prints the theorems that no longer build. One in Laws.lean
says what TLA+ says; another may break for how its proof is written, so
it is weaker evidence.

A mutant's text may be a list, each part changed alike. The source is
restored after each. Arguments keep only the mutants whose names hold one
of them. Exits 1 if one survives."""
import pathlib, re, subprocess, sys
root = pathlib.Path(__file__).resolve().parent.parent
L = root / 'lean' / 'Manyanlib' / 'Ref'

LOGIC, DEN, INST, TDEN = 'Spec/Logic.lean', 'Spec/Den.lean', 'Spec/Instance.lean', 'Spec/Temporal.lean'
MUTANTS = [
    # connectives and binders
    ("=> FALSE where its left side is", LOGIC, '(M.cond B M.TRUE M.FALSE) M.TRUE', '(M.cond B M.TRUE M.FALSE) M.FALSE'),
    ("\\/ exclusive", LOGIC, 'def disj (A B : U) : U := M.cond A M.TRUE', 'def disj (A B : U) : U := M.cond A (M.cond B M.FALSE M.TRUE)'),
    ("TRUE /\\ x is x", LOGIC, 'def conj (A B : U) : U := M.cond A (M.cond B M.TRUE M.FALSE) M.FALSE', 'def conj (A B : U) : U := M.cond A B M.FALSE'),
    ("<=> one way", LOGIC, 'M.conj (M.imp A B) (M.imp B A)', 'M.conj (M.imp A B) (M.imp A B)'),
    ("\\E x : 5 is 5", LOGIC, 'M.eq (P (M.Choice fun x => M.eq (P x) M.TRUE)) M.TRUE', 'P (M.Choice fun x => M.eq (P x) M.TRUE)'),
    ("\\A read as \\E", LOGIC, 'M.not (M.Ex fun x => M.not (P x))', 'M.Ex fun x => P x'),
    ("\\A x \\in S also asks x \\in S", LOGIC, 'M.All fun x => M.imp (M.mem x A) (P x)', 'M.All fun x => M.conj (M.mem x A) (P x)'),
    ("\\E x \\in S of any x", LOGIC, 'M.Ex fun x => M.conj (M.mem x A) (P x)', 'M.Ex fun x => P x'),
    ("CHOOSE x \\in S of any x", LOGIC, 'M.Choice fun x => M.conj (M.mem x A) (P x)', 'M.Choice fun x => P x'),
    ("\\subseteq turned round", LOGIC, 'M.bAll A fun x => M.mem x B', 'M.bAll B fun x => M.mem x A'),
    # axioms
    ("IF of a condition not a Boolean left open", LOGIC, '(A ≠ TRUE → cond A t e = e)', '(A = FALSE → cond A t e = e)'),
    ("= of different values not said FALSE", LOGIC, 'eq x y ≠ TRUE → eq x y = FALSE', 'eq x y ≠ TRUE → eq x y ≠ TRUE'),
    ("CHOOSE with no witness satisfies its condition", LOGIC, 'P t = TRUE → P (Choice P) = TRUE', 'P t = P t → P (Choice P) = TRUE'),
    ("CHOOSE of equivalent conditions may differ", LOGIC, '(∀ x, M.holds (M.iff (P x) (Q x))) → M.Choice P', '(∀ x, P x = Q x) → M.Choice P'),
    ("\\in not said a Boolean", LOGIC, 'M.holds (M.isBool (M.mem x A))', 'M.holds (M.eq (M.mem x A) (M.mem x A))'),
    ("sets of the same elements may differ", LOGIC, 'M.holds (M.iff (M.eq A B) (M.All', 'M.holds (M.imp (M.eq A B) (M.All'),
    ("UNION asks for every set", LOGIC, '(M.bEx S fun B => M.mem A B)', '(M.bAll S fun B => M.mem A B)'),
    ("SUBSET the supersets", LOGIC, '(M.bAll A fun x => M.mem x S))', '(M.bAll S fun x => M.mem x A))'),
    ("{x \\in S : P} of any x", LOGIC, '(M.conj (M.mem y S) (P y)))', '(P y))'),
    ("{e : x \\in S} of any x", LOGIC, 'M.conj (M.mem x S) (M.eq y (e x))', 'M.eq y (e x)'),
    ("no infinite set", LOGIC, 'M.mem (M.union (M.addElt x M.emptyset) x) M.infinity', 'M.mem x M.infinity'),
    ("no foundation", LOGIC, 'M.holds (M.disj (M.eq A M.emptyset)', 'M.holds (M.disj (M.eq A A)'),
    ("a function applied outside its domain", LOGIC, 'fapply : ∀ v S e, M.holds (M.mem v S) →', 'fapply : ∀ v S e, M.holds (M.eq v v) →'),
    ("functions equal whatever their domains", LOGIC, 'M.holds (M.eq (M.DOMAIN f) (M.DOMAIN g)) →', 'M.holds (M.eq (M.DOMAIN f) (M.DOMAIN f)) →'),
    ("[S -> T] of any domain", LOGIC, '(M.conj (M.eq (M.DOMAIN f) S) (M.bAll S', '(M.conj (M.eq S S) (M.bAll S'),
    ("[S -> T] of what is not a function", LOGIC, '(M.conj (M.isAFcn f) (M.conj (M.eq (M.DOMAIN f) S)', '(M.conj (M.eq f f) (M.conj (M.eq (M.DOMAIN f) S)'),
    # functions, integers, sequences
    ("EXCEPT adds its key", LOGIC, 'def except (f v e : U) : U := M.Fcn (M.DOMAIN f)', 'def except (f v e : U) : U := M.Fcn (M.addElt v (M.DOMAIN f))'),
    ("EXCEPT at every key", LOGIC, 'M.cond (M.eq x v) e (M.fapply f x)', 'e'),
    ("@@ prefers the right", LOGIC, 'M.cond (M.mem x (M.DOMAIN f)) (M.fapply f x) (M.fapply g x)', 'M.cond (M.mem x (M.DOMAIN g)) (M.fapply g x) (M.fapply f x)'),
    ("integers without induction", LOGIC, '(M.bAll S fun n => M.mem (M.fapply sc n) S)) (M.subset N S)', '(M.bAll S fun n => M.mem (M.fapply sc n) S)) (M.subset S N)'),
    ("a negative number may be natural", LOGIC, 'M.imp (M.mem (M.fapply cp k) N) (M.eq k Z)', 'M.imp (M.mem (M.fapply cp k) N) (M.eq k k)'),
    ("< read as <=", LOGIC, 'M.conj (M.leq a b) (M.not (M.eq a b))', 'M.leq a b'),
    ("a..b without b", LOGIC, 'M.conj (M.leq i k) (M.leq k j)', 'M.conj (M.leq i k) (M.less k j)'),
    ("\\div's remainder up to b", LOGIC, '(M.intvl M.zero (M.subint b M.one))', '(M.intvl M.zero b)'),
    ("a % b is a + b * (a \\div b)", LOGIC, 'M.subint a (M.multint b (M.div a b))', 'M.addint a (M.multint b (M.div a b))'),
    ("Seq(S) of sequences not empty", LOGIC, 'M.UNION (M.setOfAll M.Nat fun n => M.FuncSet (M.intvl M.one n) S)', 'M.UNION (M.setOfAll M.Nat fun n => M.FuncSet (M.intvl M.one (M.fapply M.Succ n)) S)'),
    ("\\X without the last component's set", LOGIC, 'fun f => M.bAll (M.intvl M.one (M.Len s)) fun i =>', 'fun f => M.bAll (M.intvl M.one (M.subint (M.Len s) M.one)) fun i =>'),
    ("[h : S] takes its first field's set for all", LOGIC, 'M.mem (M.fapply f (M.fapply doms i)) (M.fapply rngs i)', 'M.mem (M.fapply f (M.fapply doms i)) (M.fapply rngs M.one)'),
    ("OTHER where one guard is false", LOGIC, '(M.CaseArm (M.bAll (M.DOMAIN ps) fun i =>', '(M.CaseArm (M.bEx (M.DOMAIN ps) fun i =>'),
    # operators
    ("\\subset of a set and itself", DEN, '| "\\\\subset", [a, b] => M.conj (M.subset a b) (M.not (M.eq a b))', '| "\\\\subset", [a, b] => M.subset a b'),
    ("\\supset of a set and itself", DEN, '| "\\\\supset", [a, b] => M.conj (M.subset b a) (M.not (M.eq b a))', '| "\\\\supset", [a, b] => M.subset b a'),
    ("\\supseteq read as \\subseteq", DEN, '| "\\\\supseteq", [a, b] => M.subset b a', '| "\\\\supseteq", [a, b] => M.subset a b'),
    # states
    ("e' read in this state", DEN, 'e { m with cur := m.nxt, primed := true }', 'e { m with primed := true }'),
    ("e'' read as e'", DEN, 'if m.primed then M.default else e {', 'if m.primed then M.cond M.TRUE (e m) M.default else e {'),
    ("[A]_v without its stutter", DEN, 'fun m => M.disj (a m) (M.eq (M.prime v m) (v m))', 'fun m => M.disj (a m) M.FALSE'),
    ("<<A>>_v without v changing", DEN, 'fun m => M.conj (a m) (M.not (M.eq (M.prime v m) (v m)))', 'fun m => M.conj (a m) M.TRUE'),
    ("UNCHANGED v one way", DEN, 'fun m => M.eq (M.prime a m) (a m)', 'fun m => M.imp (a m) (M.prime a m)'),
    ("ENABLED A of the step taken", DEN, 'M.ofProp (∃ t, M.holds (a { cur := m.cur, nxt := t }))', 'M.ofProp (M.holds (a { cur := m.cur, nxt := m.nxt }))'),
    ("ENABLED A from any state", DEN, '(a { cur := m.cur, nxt := t }))', '(a { cur := t, nxt := t }))'),
    ("ENABLED A of the primes it is under", DEN, '(a { cur := m.cur, nxt := t }))', '(a { m with nxt := t }))'),
    # scopes
    ("an operator's arguments read where it is applied", DEN, '| some (.op f) => f (denArgs ρ args)\n    | some (.exp e) => if',
     '| some (.op f) => fun m => f ((denArgs ρ args).map fun | .exp e => .exp fun _ => e m | a => a) m\n    | some (.exp e) => if'),
    ("a definition without parameters captures the moment a value is", DEN, '| some (.exp e) => e\n    | some (.op _) => fun _ => M.default',
     '| some (.exp e) => fun m => e { m with primed := false }\n    | some (.op _) => fun _ => M.default'),
    ("EXCEPT's path into f, not f[k]", DEN, 'M.except f k (update (M.fapply f k) p e)', 'M.except f k (update f p e)'),
    ("EXCEPT's updates each of f", DEN, '.foldl (fun v (p, e) => M.update v (p.map', '.foldl (fun _ (p, e) => M.update (den ρ f m) (p.map'),
    ("@ is f, not f[k]", DEN, '(denUpdates ρ us).foldl (fun v (p, e) => M.update v (p.map (· m)) (e · m))', '(denUpdates ρ us).foldl (fun v (p, e) => M.update v (p.map (· m)) (fun _ => e v m))'),
    ("a filter's condition a map", DEN, '| .filter => fun m => M.subsetOf (S m) (B m)', '| .filter => fun m => M.setOfAll (S m) (B m)'),
    ("a recursive function's own body at its own value", DEN, 'M.eq f (M.Fcn (S m) fun u =>', 'M.eq (M.DOMAIN f) (M.DOMAIN <| M.Fcn (S m) fun u =>'),
    # the prelude
    ("0 ^ 0 is 1", DEN, ['IF b \\\\in Nat /\\\\ (a # 0 \\\\/ b # 0) THEN', '(.op "IF" [.op "/\\\\" [.op "\\\\in" [.name "b", .name "Nat"], .op "\\\\/" [.op "#" [.name "a", .int 0], .op "#" [.name "b", .int 0]]],'],
     ['IF b \\\\in Nat THEN', '(.op "IF" [.op "\\\\in" [.name "b", .name "Nat"],']),
    ("Assert(FALSE, m) is FALSE", DEN, ['ELSE CHOOSE v : TRUE"', '.bind .choose "v" (.name "$any") (.bool true)]'], ['ELSE FALSE"', '.bool false]']),
    ("Tail(<<>>) is <<>>", DEN, ['"CASE s # << >> -> [i \\\\in 1..(Len(s)-1) |-> s[i+1]]"', '.case [(.op "#" [.name "s", .op "<<>>" []],\n    ', '[.name "i", .int 1]]))] none),'],
     ['"[i \\\\in 1..(Len(s)-1) |-> s[i+1]]"', '(', '[.name "i", .int 1]]))),']),
    ("Permutations of functions not onto", DEN, ['{f \\\\in [S -> S] : \\\\A w \\\\in S : \\\\E v \\\\in S : f[v]=w}', '(.bind .all "w" (.name "S") (.bind .ex "v"'],
     ['{f \\\\in [S -> S] : \\\\E w \\\\in S : \\\\E v \\\\in S : f[v]=w}', '(.bind .ex "w" (.name "S") (.bind .ex "v"']),
    # renaming each LET apart
    ('uniq: a name is not renamed', 'Spec/Uniq.lean', '| .name x => .name (m x)', '| .name x => .name x'),
    ("uniq: a LET's body keeps the old name", 'Spec/Uniq.lean', "(body.uniqAt L (fun y => if y = x then x' else m y) (letPath path x))\n  | .case", '(body.uniqAt L m (letPath path x))\n  | .case'),
    ('uniq: a quantifier does not shadow', 'Spec/Uniq.lean', '(body.uniqAt L (shadow [x] m) (subPath path 1))', '(body.uniqAt L m (subPath path 1))'),
    ('uniq: a LAMBDA does not shadow', 'Spec/Uniq.lean', '.lambda ps (body.uniqAt L (shadow ps m) (subPath path 0))', '.lambda ps (body.uniqAt L m (subPath path 0))'),
    ("uniq: a LET's parameters do not shadow", 'Spec/Uniq.lean', "\n    .letIn x' ps (d.uniqAt L (shadow ps m) (subPath path 0))", "\n    .letIn x' ps (d.uniqAt L m (subPath path 0))"),
    ('uniq: a LET of a name read as it is is renamed', 'Spec/Uniq.lean', "let x' := if x ∈ specials then x else uniqName L path x", "let x' := uniqName L path x"),
    ('uniq: new names no longer than the names written', 'Spec/Uniq.lean', '(((specials ++ e.written).map String.length).sum + 1)', '(((specials ++ e.written).map String.length).sum)'),
    ("uniq: a LET's name does not grow with its place", 'Spec/Uniq.lean', 'def uniqName (L : Nat) (path x : String) : String := ("".pushn \'#\' L ++ path) ++ "/" ++ x', 'def uniqName (L : Nat) (path x : String) : String := "".pushn \'#\' L ++ x'),
    ("uniq: an operator's name is not renamed", 'Spec/Uniq.lean', '| .op o args => .op (m o) (', '| .op o args => .op o ('),
    # recursion
    ("a recursive operator's equation ignored", DEN, 'then Classical.choose h else M.fixedOp (M.knotBody mean)', 'then M.fixedOp (M.knotBody mean) else M.fixedOp (M.knotBody mean)'),
    ("a recursive operator with no solution default", DEN, 'then Classical.choose h else M.fixedOp (M.knotBody mean)', 'then Classical.choose h else fun _ => M.default'),
    ("definitions that apply each other read in turn", DEN, '(∃ u ∈ g, ∃ y ∈ g.flatMap defNames, ment y u) (Classical.propDecidable _)\n', '(∃ u ∈ g.drop g.length, ∃ y ∈ g.flatMap defNames, ment y u) (Classical.propDecidable _)\n'),
    ("a mention in a binder's set missed", DEN, '| bindSet {b y s body} : Mentions x s →', '| bindSet {b y s body} : Mentions x s → x = y →'),
    # modules
    ("an instance's parameters after the definition's", INST, ['(as.take ps.length)', '(as.drop ps.length)'], ['(as.drop (as.length - ps.length))', '(as.take (as.length - ps.length))']),
    ("an instance's LOCAL definitions exported", INST, '(((defined mods n N (σN [])).filter (·.1)).map (·.2.1))', '((defined mods n N (σN [])).map (·.2.1))'),
    ("a LOCAL definition exported", INST, '(!m.locals.contains x, x,', '(true, x,'),
    ("a LOCAL instance exported", INST, '(!i.isLocal, pre ++ x,', '(true, pre ++ x,'),
    ("an instance's module sees the names here", INST, '((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope', '((i.substs.lookup c).getD (.name c)))) ++ ρ ++ M.preludeScope'),
    ("an instance captures: its expressions read among the names it defines", INST, 'M.substMeaning (declaredArity mods n N c) ρ ((i.substs', 'M.substMeaning (declaredArity mods n N c) (((defined mods n N ρ).map (·.2)) ++ ρ) ((i.substs'),
    ("an instance of a constant not substituted", INST, '((i.substs.lookup c).getD (.name c)))) ++', '((i.substs.lookup c).getD (.op "?" [])))) ++'),
    ("the constants a module extends not substituted", INST, '| some e => declared mods n e\n', '| some _ => []\n'),
    ("a definition here replaced by an instance's", INST, '(names.reverse.filter fun x => !seen.contains (pre ++ x))', 'names.reverse'),
    ("an instance after the definition below it", INST, '(m.instances.filter (·.after == k)).map .inr ++ (m.defs[k]?.map .inl).toList', '(m.defs[k]?.map .inl).toList ++ (m.instances.filter (·.after == k)).map .inr'),
    ("an operator constant given every argument", INST, '| .op f => .op fun as => f (M.fitArgs k as)', '| .op f => .op f'),
    # temporal formulas
    ("tden: [] of the first step", TDEN, '| "[]", _, [a] => fun b => ∀ i, a fun k => b (i + k)', '| "[]", _, [a] => fun b => a fun k => b (0 + k)'),
    ("tden: <> read as []", TDEN, '| "<>", _, [a] => fun b => ¬ ∀ i, ¬ a fun k => b (i + k)', '| "<>", _, [a] => fun b => ∀ i, a fun k => b (i + k)'),
    ("tden: ~> strictly later", TDEN, '¬ ∀ j, ¬ g fun k => b (i + (j + k))', '¬ ∀ j, ¬ g fun k => b (i + (j + 1 + k))'),
    ("tden: ~> of the first step", TDEN, '| "~>", _, [a, g] => fun b => ∀ i, a (fun k => b (i + k)) →', '| "~>", _, [a, g] => fun b => ∀ i, i = 0 → a (fun k => b (i + k)) →'),
    ("tden: SF defined as WF", TDEN, 'fun b => (∀ i, ¬ ∀ j, ¬ M.atom ρ (.op "ENABLED"', 'fun b => (¬ ∀ i, ¬ ∀ j, M.atom ρ (.op "ENABLED"'),
    ("tden: WF defined as SF", TDEN, '| "WF_", [v, a], _ => fun b => ∀ i, (∀ j, M.atom ρ (.op "ENABLED"', '| "WF_", [v, a], _ => fun b => ∀ i, (∀ j, ¬ ∀ l, l ≥ j → ¬ M.atom ρ (.op "ENABLED"'),
    ("tden: WF of ENABLED A, not ENABLED <<A>>_v", TDEN, '(∀ j, M.atom ρ (.op "ENABLED" [.op "<<A>>_" [a, v]])', '(∀ j, M.atom ρ (.op "ENABLED" [a])'),
    ("tden: SF of A, not <<A>>_v", TDEN, '      ∀ i, ¬ ∀ j, ¬ M.atom ρ (.op "<<A>>_" [a.unmark, v])', '      ∀ i, ¬ ∀ j, ¬ M.atom ρ a.unmark'),
    ("tden: a temporal \\E of every value", TDEN, '∃ u, M.inBound ρ s u b ∧', '∀ u, M.inBound ρ s u b →'),
    ("tden: an atom of the second step", TDEN, 'M.atomAt ρ e ⟨b 0, b 1, false⟩', 'M.atomAt ρ e ⟨b 1, b 2, false⟩'),
]

DECL = re.compile(r'^(?:@\[.*?\] *)?(?:private |protected |noncomputable |local )*(theorem|def|structure|inductive|instance|example|abbrev|#\w+)\s*(\S*)')

def decl(path, line):
    """The declaration a line of a file is in."""
    for l in reversed((root / path).read_text().split('\n')[:line]):
        if m := DECL.match(l): return m[1], m[2]
    return '', '?'

only = sys.argv[1:]
MUTANTS = [m for m in MUTANTS if not only or any(o in m[0] for o in only)]
MUTANTS = [(n, f, a, b) if isinstance(a, list) else (n, f, [a], [b]) for n, f, a, b in MUTANTS]
bad = [(n, x) for n, f, a, b in MUTANTS for x in a if (L / f).read_text().count(x) != 1]
for n, x in bad: print(f'{n}: found {sum((L / f).read_text().count(x) for m, f, a, _ in MUTANTS if m == n)} times: {x}')
assert not bad

BUILD = ['lake', 'build', 'Manyanlib.Ref.Audit']
survived = 0
for name, f, a, b in MUTANTS:
    p = L / f
    src = p.read_text()
    try:
        mutant = src
        for x, y in zip(a, b): mutant = mutant.replace(x, y)
        p.write_text(mutant)
        r = subprocess.run(BUILD, cwd=root, capture_output=True, text=True)
        errors = [decl(e, int(l)) + (pathlib.Path(e).name,) for e, l in
                  re.findall(r'^error: (\S+?\.lean):(\d+):', r.stdout + r.stderr, re.M)]
        broken = list(dict.fromkeys(f'{file[:-5]}.{d}' for kind, d, file in errors))
        if r.returncode == 0: survived += 1; print(f'{name}: SURVIVED', flush=True)
        elif not any(kind in ('theorem', 'example') for kind, _, _ in errors):
            survived += 1; print(f'{name}: does not build ({", ".join(broken)})', flush=True)
        else: print(f'{name}: {", ".join(broken)}', flush=True)
    finally:
        p.write_text(src)
subprocess.run(BUILD, cwd=root, capture_output=True)
print(f'{len(MUTANTS) - survived}/{len(MUTANTS)} mutants caught')
sys.exit(1 if survived else 0)
