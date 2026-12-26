# manyan-pyspec

**EXPERIMENTAL.** This is a demo of how to use Manyan's Intermediate Representation (IR) feature.

manyan-pyspec is a spec language that has Python's syntax and TLA+'s meaning.
It parses a spec with Python's `ast` module, translates it to the IR of the
[Manyan](https://github.com/soasme/manyan) model checker, and checks it. It
never runs the spec as Python. See
[Writing a frontend for Manyan](../../docs/frontend.md)
for the IR.

## Example

[`specs/diehard.py`](specs/diehard.py) asks how to measure 4 gallons with
a 3 gallon jug and a 5 gallon jug. Part of it:

```python
from Integers import *

big = Variable()
small = Variable()


def Init():
    return big == 0 and small == 0


def FillBig():
    return big_next == 5 and unchanged(small)

# ... five more actions


def Next():
    return (FillBig() or FillSmall() or EmptyBig() or EmptySmall()
            or BigToSmall() or SmallToBig())


@invariant
def NotSolved():
    return big != 4
```

The invariant says the jugs never hold 4 gallons. Manyan finds that they can,
and the trace is the answer:

```console
$ make lib
$ MANYAN_LIB=$PWD/libmanyan.so PYTHONPATH=python:examples/pyspec \
    python3 -m manyan_pyspec examples/pyspec/specs/diehard.py
Invariant NotSolved is violated.

State 1: Init
  big = 0
  small = 0

State 2: FillBig, line 15
  big = 5
  small = 0

State 3: BigToSmall, line 32
  big = 2
  small = 3

State 4: EmptySmall, line 27
  big = 2
  small = 0

State 5: BigToSmall, line 31
  big = 0
  small = 2

State 6: FillBig, line 15
  big = 5
  small = 2

State 7: BigToSmall, line 32
  big = 4
  small = 3

66 states generated, 13 distinct, depth 7.
```

On macOS the library is `libmanyan.dylib`.

The other examples are [`counter.py`](specs/counter.py), with a liveness
property under weak fairness, and [`mutex.py`](specs/mutex.py), two
processes and a lock.

The command exits with TLC's status: 0 for no error, 12 for a violated
invariant, 13 for a violated temporal property. It exits with 1 when it rejects
the spec. On macOS the library is `libmanyan.dylib`. The in-process check does
not run on Windows.

## What is supported

A spec is one module or several. Each definition ends in one `return`, and a
name is defined before it is used, as in TLA+. Two things differ from Python:
tuples count from 1, and a `for` binds a name over a TLA+ set, not over a
Python iterable.

### Modules

| Spec | TLA+ |
|---|---|
| `from Naturals import *`, `from Sequences import Len` | `EXTENDS`: Naturals, Integers, Sequences, FiniteSets, TLC, Bags; and the few names a port uses of CommunityModules' SequencesExt and SVG, found under `properties=["TLA-Library=DIR"]` |
| `from M import *`, `from M import Op, x` | `EXTENDS M`, the module `M.py` beside this one; only what is imported can be named |
| `import M as L` | `L == INSTANCE M` |
| `L = instance("M", c=e, v=w)` | `L == INSTANCE M WITH c <- e, v <- w` |
| `instance("M", c=e)` alone | `INSTANCE M WITH c <- e` |
| `def L(x): return instance("M", c=x)` | `L(x) == INSTANCE M WITH c <- x` |
| `L.Op(a)`, `L(x).Op(a)` | `L!Op(a)`, `L(x)!Op(a)` |

Numbers need `from Naturals import *` or `Integers`, and unary minus needs
`Integers`.

An instanced module's `@invariant`, `@temporal` and `WF_vars` are not the
model's: only the checked module's are, and those of what it `EXTENDS`.

### Statements

| Spec | TLA+ |
|---|---|
| `x = Variable()` | `VARIABLE x` |
| `N = Constant()`, `N = Constant(3)` | `CONSTANT N`, assigned by the model or here |
| `Send = Constant(arity=2)` | `CONSTANT Send(_, _)`, which the model replaces |
| `Name = e` | `Name == e` |
| `f = {x: ... f[x - 1] ... for x in S}` | `f[x \in S] == ...` |
| `def Op(p, q): return e` | `Op(p, q) == e`; a parameter the body calls is an operator; `Op` may call itself |
| `name = e` or `def` before `return` | `LET ... IN` |
| `assume(P)` | `ASSUME P` |

### Expressions

| Spec | TLA+ |
|---|---|
| `x_next`, `prime(e)`, `unchanged(x, y)` | `x'`, `e'`, `UNCHANGED <<x, y>>` |
| `and`, `or`, `not`, `implies(a, b)`, `equiv(a, b)` | `/\`, `\/`, `~`, `=>`, `<=>` |
| `==`, `!=`, `<`, `<=`, `>`, `>=`, `in`, `not in` | `=`, `#`, `<`, `<=`, `>`, `>=`, `\in`, `\notin` |
| `+`, `-`, `*`, `//`, `%`, `**` | `+`, `-`, `*`, `\div`, `%`, `^` |
| `range(a, b + 1)` | `a..b` |
| integers, `True`, `False`, strings, `BOOLEAN`, `STRING` | the same values |
| `{1, 2}`, `set()` | `{1, 2}`, `{}` |
| `S \| T`, `S & T`, `S.difference(T)`, `S.issubset(T)` | `\cup`, `\cap`, `\`, `\subseteq` |
| `union(S)`, `subsets(S)`, `product(S, T)` | `UNION S`, `SUBSET S`, `S \X T` |
| `{x for x in S if P}`, `{f(x) for x in S}` | `{x \in S : P}`, `{f(x) : x \in S}` |
| `all(P for x in S if Q)`, `any(P for x in S if Q)` | `\A x \in S : Q => P`, `\E x \in S : Q /\ P` |
| `any(P for x in S for y in T)`, `any(any(P for y in T) for x in S)` | `\E x \in S, y \in T : P`, `\E x \in S : \E y \in T : P`, which TLC enumerates in another order |
| `for a, b in S` | `<<a, b>> \in S` |
| `choose(x for x in S if P)`, `choose(lambda v: P)` | `CHOOSE x \in S : P`, `CHOOSE v : P` |
| `{x: e for x in S}`, `{(x, y): e for x in S for y in T}` | `[x \in S \|-> e]`, `[x \in S, y \in T \|-> e]` |
| `f[a]`, `f[a, b]`, `domain(f)`, `functions(S, T)` | `f[a]`, `f[a, b]`, `DOMAIN f`, `[S -> T]` |
| `{**f, k: v, j: w}` | `[f EXCEPT ![k] = v, ![j] = w]` |
| `prior`, `{**f, k: {**prior, j: v}}` | `@`, `[f EXCEPT ![k][j] = v]` |
| `{"a": 1}`, `r.a`, `records(a=S)` | `[a \|-> 1]`, `r.a`, `[a : S]` |
| `(a, b)`, `t[1]` | `<<a, b>>`, `t[1]`, the first element |
| `a if c else b`, `case((c, a), (d, b), other=e)` | `IF c THEN a ELSE b`, `CASE c -> a [] d -> b [] OTHER -> e` |
| `lambda x: e` | `LAMBDA x : e` |
| `concat(s, t)`, `maps_to(k, v)`, `override(f, g)` | `s \o t`, `k :> v`, `f @@ g` |
| `bag_add(B, C)`, `bag_remove(B, C)`, `bag_within(B, C)` | `B (+) C`, `B (-) C`, `B \sqsubseteq C` |

The `for`s of one set or function are bound together, as TLA⁺ binds them: the set of one cannot use what
another binds. Write `union({{f(a, b) for b in T(a)} for a in S})`.

### Temporal formulas

| Spec | TLA+ |
|---|---|
| `always(P)`, `eventually(P)`, `leads_to(P, Q)` | `[]P`, `<>P`, `P ~> Q` |
| `step(A, v)`, `angle(A, v)`, `enabled(A)` | `[A]_v`, `<<A>>_v`, `ENABLED A` |
| `WF(v, A)`, `SF(v, A)` | `WF_v(A)`, `SF_v(A)` |

A name that Python or this language keeps for itself takes one `_`: `in_` is
TLA+'s `in`, and `from_` is `from`.

### The model

A spec of one model can say it itself: `def Init():`, `def Next():`,
`@invariant`, `@temporal`, and `WF_vars(Next())` for the spec
`Init /\ [][Next]_vars /\ WF_vars(Next)`, where `vars` is every variable.

A `models.py` beside the modules states one model or more, as a `.cfg` does:

```python
model("MCInnerFIFO", module="MCInnerFIFO", specification="Spec", invariants=["TypeInvariant"],
      constraints=["qConstraint"], constants={"Message": {ModelValue("m1")}, "qLen": 3})
```

Its arguments are `module`, `init`, `next`, `specification`, `invariants`,
`properties`, `constraints`, `action_constraints`, `postconditions`,
`symmetry`, `view`, `alias`, `check_deadlock`, `constants` and `replace`
(`CONSTANT Jug <- MCJug`; `replace={"Voting": {"Ballot": "MCBallot"}}` is
`Ballot <-[Voting] MCBallot`, in that module only).

## One executable

A spec can be built into one program that checks it. Copy that program to a
machine that has no Python and no Manyan, and run it there.

### Build

You need what a check needs (Python and `libmanyan`), a C compiler (`CC`, by
default `cc`) and Manyan's sources (`MANYAN_SRC`, by default this repository).
From the root of this repository:

```sh
make lib
export MANYAN_LIB=$PWD/libmanyan.so PYTHONPATH=python:examples/pyspec
python3 -m manyan_pyspec build examples/pyspec/specs/diehard.py -o diehard
```

A spec states its model with `@invariant` and the like. For a model that a
`models.py` beside the spec states, give the directory and the model's name:

```sh
python3 -m manyan_pyspec build examples/pyspec/specs/DieHard DieHard -o diehard
```

The build writes out, in C, the calls that make the spec's IR, and compiles
them with `manyan.c`. The first build takes a minute or so, mostly on
`manyan.c`; later builds reuse the object, kept in `~/.cache/manyan-pyspec`
(or `$XDG_CACHE_HOME`). Away from Manyan's sources, a build links the
`libmanyan.a` that the Linux and macOS wheels of `manyan` carry, and needs
only a C compiler; `MANYAN_SRC` names sources to compile instead. A spec that is rejected is rejected here, with its
file, line and column.

### Run

```console
$ ./diehard -workers 4
manyan version 0.35.1
Finished computing initial states: 1 distinct state generated.
Error: Invariant NotSolved is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\ big = 0
/\ small = 0
...
66 states generated, 13 distinct states found, 1 states left on queue.
The depth of the complete state graph search is 7.
```

It takes Manyan's flags and exits with Manyan's status, 12 here. The line
numbers in a trace are the Python spec's.

### What it gives up

- The spec and its model are fixed when it is built. To change a constant,
  edit the model and build again.
- The report is the one `manyan` prints on a TLA+ spec: values are written as
  in TLA+, such as `/\ big = 0`. `python3 -m manyan_pyspec SPEC.py` prints
  a shorter report.
- `-mcp`, `-join`, `-add`, `-remove`, `-lock` and `-sync` are not there.
- It runs on the system and processor it was built for.

### Linux and macOS

On Linux the program is linked statically and loads nothing. The linker warns
about `dlopen` and `getaddrinfo`: `-jit` and `-coordinator` need, when they
run, the shared libraries of the glibc version used to build. A check without
those two flags needs nothing.

macOS has no static system library, so the program loads `libSystem`, which
every Mac has, and nothing else.

## What is not supported

manyan-pyspec rejects these with the file, line and column:

- statements other than the ones above: `if`, `for`, `while`, `class` and the rest
- `is`, chained comparisons such as `0 <= x < 3`, `/`
- lists and list comprehensions, slices, `:=`, floats, `None`
- default and `*` arguments, and keywords other than those of `records`, `case`, `instance` and `Constant`
- mutual recursion, `LOCAL`, and theorems

Where the IR falls short of what this front end needs, there is an issue:

- A constant below -2^63 cannot be given at all
  ([#295](https://github.com/soasme/manyan/issues/295)), and one past 64 bits
  crashes without `-strict`
  ([#296](https://github.com/soasme/manyan/issues/296)).
- An error that names no line: an invariant that is not a state predicate, a
  parameterized `Init`, `Next`, invariant or property, and a deadlock
  ([#297](https://github.com/soasme/manyan/issues/297)).

## Ports of tlaplus/Examples

[`specs/`](specs) holds ports of
[tlaplus/Examples](https://github.com/tlaplus/Examples) models, written by
hand from the TLA+, under its [licence](specs/LICENSE.md). Each is checked
against its original in Manyan's text front end: the same verdict, violated
property, state counts, depth, trace and, up to 100,000 states, the same state
graph with its actions. The counts must also be those the Examples manifest
records, and `models.py` must state what the `.cfg` states.

## Develop

From the root of this repository:

```sh
make test-pyspec
```

It runs the tests with pytest on this repository's own Python package and
library, then `ty check`. Both come from `uv`. `make test-pyspec-ports` fetches
tlaplus/Examples and checks every port; CI runs it on a push to `main`, and weekly
with `PYSPEC_BINARIES=1`, which also builds every port as a binary, split over
four jobs by `PYSPEC_SHARD=1/4` to `4/4`. A shard fails if it runs fewer tests
than it is given, as by a skip.

Each demo spec has a twin in TLA+ text under [`tests/tla`](tests/tla), and
[`tests/forms`](tests/forms) has specs that use every form above, each with a
twin that must give the same state graph.
