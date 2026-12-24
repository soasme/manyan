# manyan-pyspec

**EXPERIMENTAL.** This is a demo. The language and the API can change or go away.

This is the maintained copy of [soasme/manyan-pyspec](https://github.com/soasme/manyan-pyspec). It runs on this repository's own Python package and library.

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

State 2: FillBig, line 13
  big = 5
  small = 0

State 3: BigToSmall, line 30
  big = 2
  small = 3

State 4: EmptySmall, line 25
  big = 2
  small = 0

State 5: BigToSmall, line 29
  big = 0
  small = 2

State 6: FillBig, line 13
  big = 5
  small = 2

State 7: BigToSmall, line 30
  big = 4
  small = 3

66 states generated, 13 distinct, depth 7.
```

The other examples are [`counter.py`](specs/counter.py), with a liveness
property under weak fairness, and [`mutex.py`](specs/mutex.py), two
processes and a lock.

The command exits with TLC's status: 0 for no error, 12 for a violated
invariant, 13 for a violated temporal property. It exits with 1 when it rejects
the spec. On macOS the library is `libmanyan.dylib`. The in-process check does
not run on Windows.

## What is supported

| Spec | TLA+ |
|---|---|
| `x = Variable()` | `VARIABLE x` |
| `N = Constant(3)` | `CONSTANT N`, assigned 3 |
| `def Init():` and `def Next():` | the initial predicate and the next-state relation, both required |
| `def Enter(p): return ...` | `Enter(p) == ...` |
| `Enter(p)`, `Next()` | `Enter(p)`, `Next` |
| `x_next` | `x'` |
| `and`, `or`, `not` | `/\`, `\/`, `~` |
| `==`, `!=`, `<`, `<=`, `>`, `>=` | `=`, `#`, `<`, `<=`, `>`, `>=` |
| `+`, `-`, `*`, `//`, `%` | `+`, `-`, `*`, `\div`, `%` |
| integers, `True`, `False`, strings | the same values |
| `{1, 2}`, `set()`, `x in S`, `x not in S` | `{1, 2}`, `{}`, `x \in S`, `x \notin S` |
| `{x for x in S if P}` | `{x \in S : P}` |
| `all(P for x in S)`, `any(P for x in S)` | `\A x \in S : P`, `\E x \in S : P` |
| `all(P for x in S if Q)` | `\A x \in S : Q => P` |
| `any(P for x in S if Q)` | `\E x \in S : Q /\ P` |
| `(a, b)`, `t[1]` | `<<a, b>>`, `t[1]`, the first element |
| `{"name": "a"}`, `r["name"]` | `[name \|-> "a"]`, `r.name` |
| `unchanged(x, y)` | `UNCHANGED <<x, y>>` |
| `@invariant` | `INVARIANT` in the model |
| `@temporal`, `always(P)`, `eventually(P)` | `PROPERTY` in the model, `[]P`, `<>P` |
| `WF_vars(Next())` at the top level | the spec `Init /\ [][Next]_vars /\ WF_vars(Next)`, where `vars` is every variable |

Each definition is one `return`, after an optional docstring. Define a name
before you use it, as in TLA+. A primed variable is the variable's name and
`_next`, so no other name can end in `_next`.

Two things differ from Python. Tuples count from 1. A `for` in `all` or `any`
binds a name over a TLA+ set, not over a Python iterable.

## What is not supported

manyan-pyspec rejects these with the line and column:

- statements other than the ones above: assignment inside a `def`, `if`, `for`,
  `while`, `import`, `class` and the rest
- `is`, chained comparisons such as `0 <= x < 3`, `/`, `**`
- lists, list and dict comprehensions, `{f(x) for x in S}`, slices, attributes
- `lambda`, `:=`, conditional expressions, floats, `None`
- default, keyword and `*` arguments

The demo also leaves out much of TLA+: functions and `EXCEPT`, union and the
other set operators, `CHOOSE`, `LET`, `IF`, `CASE`, strong fairness, the
standard modules past `Integers`, more than one module, and any command line
option of Manyan's.

Where the IR falls short of what this front end needs, there is an issue:

- Integers past 64 bits go through `numeral`, because `IR.int` cuts them to 0
  ([#294](https://github.com/soasme/manyan/issues/294)). A constant below -2^63
  cannot be given at all
  ([#295](https://github.com/soasme/manyan/issues/295)), and one past 64 bits
  crashes without `-strict`
  ([#296](https://github.com/soasme/manyan/issues/296)).
- An error that names no line: an invariant that is not a state predicate, a
  parameterized `Init`, `Next`, invariant or property, and a deadlock
  ([#297](https://github.com/soasme/manyan/issues/297)).

## Develop

From the root of this repository:

```sh
make test-pyspec
```

It runs the tests with pytest on this repository's own Python package and
library, then `ty check`. Both come from `uv`.

Each example has a twin in TLA+ text under [`tests/tla`](tests/tla). The tests
check that both give the same verdict, state counts and trace.
