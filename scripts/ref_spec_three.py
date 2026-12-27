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
 ("ENABLED A from any state", DEN, '"ENABLED", [a] => fun m => M.ofProp (∃ t, M.holds (a { cur := m.cur, nxt := t }))', '"ENABLED", [a] => fun m => M.ofProp (∃ t, M.holds (a { cur := t, nxt := t }))'),
 ("ENABLED A of the primes it is under", DEN, '"ENABLED", [a] => fun m => M.ofProp (∃ t, M.holds (a { cur := m.cur, nxt := t }))', '"ENABLED", [a] => fun m => M.ofProp (∃ t, M.holds (a { m with nxt := t }))'),
 ("tden: an atom of the second step", TDEN, 'def atom (ρ : Scope U) (e : Expr) (b : Behavior U) : Prop := M.atomAt ρ e ⟨b 0, b 1, false⟩', 'def atom (ρ : Scope U) (e : Expr) (b : Behavior U) : Prop := M.atomAt ρ e ⟨b 1, b 2, false⟩'),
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
