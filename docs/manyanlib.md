# Manyanlib: TLA⁺'s semantics as a Lean library

Manyanlib is the reference semantics of TLA⁺ that Manyan's `-strict` and
`manyan-sem` follow, as a Lean 4 library. It reads TLA⁺ modules and TLC
configurations, evaluates expressions, and checks models as TLC does.
Where its answer falls in the fragment its proofs cover, it comes with
a theorem: the value is TLA⁺'s in every model of TLAPS's axioms.

Use it to:

- evaluate or check TLA⁺ from a Lean program;
- test another tool's answers against a definition of TLA⁺ that does not
  depend on TLC;
- prove things about what a TLA⁺ expression or module means.

The library is the repository's root package (`lakefile.toml`, sources
in `lean/`). Its version is Manyan's.

## Adding it to a project

A project uses the Lean toolchain of the release it requires. For 0.36.18
that is `leanprover/lean4:v4.34.0`, in the release's `lean-toolchain`:

```sh
echo leanprover/lean4:v4.34.0 > lean-toolchain
```

Then require Manyanlib at the release's tag, in `lakefile.toml`:

```toml
[[require]]
name = "manyanlib"
git = "https://github.com/soasme/manyan"
rev = "v0.36.18"
```

or in `lakefile.lean`:

```lean
require manyanlib from git "https://github.com/soasme/manyan" @ "v0.36.18"
```

```sh
lake update    # clones the repository at v0.36.18
lake build
```

Each release ships Manyanlib's build for Linux (x86-64) and macOS (arm64)
as `manyanlib-<target>.tar.gz`. On those platforms `lake build` downloads
it and does not check the proofs again: a first build takes seconds. On
other platforms it builds them, which takes longer. The build prints the
library's own warnings again as it replays them; they need no action.

## Evaluating an expression

```lean
import Manyanlib
open Manyanlib

def shown (s : String) : String :=
  match evalString s with
  | .ok (.value v) => v.show
  | .ok (.undefined why) => s!"undefined: {why}"
  | .ok (.unknown why) => s!"unknown: {why}"
  | .error e => s!"parse error: {e}"

#eval shown "{x \\in 1..5 : x % 2 = 1}"   -- "{1, 3, 5}"
#eval shown "<<>>[1]"                      -- "undefined: a function applied outside its domain"
#eval shown "\\A x \\in Nat : x >= 0"      -- "unknown: a quantifier over a set not enumerated"
```

An answer is an `Outcome`:

| Outcome | Means |
|---|---|
| `.value v` | the expression's value |
| `.undefined why` | TLA⁺ leaves the value open, so any value is right: `<<>>[1]`, `1 + "a"` |
| `.unknown why` | Manyanlib cannot compute it, and claims nothing: a quantifier over `Nat` |

`Val.show` prints a value as TLC prints it.

| Function | Gives |
|---|---|
| `parseExpr : String → Except String Expr` | an expression, as SANY reads one |
| `eval : Expr → Outcome Val` | the value of a constant expression |
| `evalString : String → Except String (Outcome Val)` | `parseExpr`, then `eval` |
| `equal : Val → Val → Outcome Bool` | whether two values are equal, as TLA⁺'s `=` |
| `Val.show : Val → String` | a value as TLC prints it |

## Checking a model

`load` reads a module from its file, with the modules it uses.
`parseConfig` reads a TLC configuration, and `check` checks the model
as TLC does: first the assumptions, then the states the specification
reaches, its invariants, deadlock and properties.

```lean
import Manyanlib
open Manyanlib

def main (args : List String) : IO UInt32 := do
  let path := args.headD "DieHard.tla"
  let (m, mods) ← load path
  let cfg ← IO.ofExcept (parseConfig (← IO.FS.readFile (System.FilePath.withExtension path "cfg")))
  match check mods m cfg with
  | .value (.verdict v) =>
    IO.println s!"{v.states} distinct states, depth {v.depth}"
    for (name, depth) in v.invariants do
      IO.println s!"invariant {name} violated, first at depth {depth}"
    pure 0
  | .value (.cut depth invariants _) =>
    for (name, d) in invariants do
      IO.println s!"invariant {name} violated, first at depth {d} (search cut at {depth})"
    pure 0
  | .value .assumeFalse => IO.println "an assumption is FALSE"; pure 1
  | .value .assumptionsHold => IO.println "the assumptions hold"; pure 0
  | .undefined why => IO.println s!"undefined: {why}"; pure 2
  | .unknown why => IO.println s!"unknown: {why}"; pure 2
```

On Manyan's `examples/DieHard` this prints what TLC finds:

```
16 distinct states, depth 8
invariant NotSolved violated, first at depth 7
```

| Function | Gives |
|---|---|
| `load (path) (library := [])` | the module in `path`, and the modules it uses: those in its file, then files beside it, then in `library` (as `-DTLA-Library`), else SANY's standard modules |
| `parseModules : String → Except String (List Module)` | the modules of a file's text: its main module first |
| `parseConfig : String → Except String Config` | a TLC configuration file |
| `check (mods) (m) (cfg) (univ := none) : Outcome Result` | the model's verdict |
| `proofReport (mods) (m) (cfg) : Outcome (List String)` | which of `check`'s verdicts are theorems |

`check` returns a `Result`:

| `Result` | Means |
|---|---|
| `.verdict v` | the whole search: `v.states`, `v.init`, `v.depth`, `v.invariants` (each violated invariant, and the least depth of a state that violates it), `v.deadlock`, and `v.properties` (each property, whether it holds) |
| `.cut depth invariants deadlock` | a search cut short at `depth`, with the errors found up to it. Without `univ`, the search deepens level by level and may stop early |
| `.assumeFalse` | an assumption is `FALSE` |
| `.assumptionsHold` | the configuration names no behavior, and each assumption holds |

`univ` is a set of records of the variables, such as `[x : 0..2]`: the
states the search and `ENABLED` range over. Without it, states are
enumerated as the actions give them, as TLC does.

## What is proved

`proofReport` says which verdicts of a check are theorems of the module
as written. `manyan-sem proof` prints the same lines:

```lean
match proofReport mods m cfg with
| .value lines => for l in lines do IO.println l
| .undefined why | .unknown why => IO.println why
```

```
invariant NotSolved proved as written
deadlock proved as written
```

The theorems themselves are in `Manyanlib.Theorems`:

- `eval_sound`: for an expression `e` with `inFragment e = true`, if
  `eval e = .value v`, then in every model of TLAPS's axioms `e` means
  `v`.
- `equal_sound`: where `equal` decides that two such expressions'
  values are equal or not, so does every model.
- `written_invariant_holds`, `written_invariant_violated`,
  `written_deadlock_reached`, `written_deadlock_free`,
  `written_property_holds`, `written_property_holds_model`: the verdicts
  of a module as written.

```lean
example {e : Expr} {v : Val} (hc : inFragment e = true) (h : eval e = .value v) :=
  eval_sound hc h   -- v is e's value in every model of TLAPS's axioms
```

The models are those of `Manyanlib.Semantics`: `Model`, a type of values
with TLA⁺'s operators; `Model.Axioms`, TLAPS's object logic ported line by
line from Isabelle/TLA+ (`lean/SPEC.md`); and `consistent`, a model that
satisfies them. That module is the specification to read and trust.
Everything else is proved against it. `lean/Manyanlib/Ref/Audit.lean`
fails the build if a headline theorem rests on an axiom beyond Lean's
three (`propext`, `Classical.choice`, `Quot.sound`).

### A module's own theorems (experimental)

`manyan-sem prove M.tla` writes a Lean file with a goal for each step of
`M`'s `THEOREM`s, proved where it can (INV1, WF1 and SF1, refinement,
`ASSUME`/`PROVE` and its kin, `grind` on the rest) and left `sorry`
where it cannot. A theorem none of whose steps is left open is proved of
the module as written, and a temporal one of the formula the checker's
verdicts read. Its input and output may change in any release;
`lean/README.md` ("A module's own theorems") says what it reads.

### Types

`Manyanlib.Types` says what a type annotation means and proves it of the
rules that give types: `x : T` is `x \in T`.

- `Ty`: the types of the [Type Annotation Standard](standards/types.md)
  but `Real` and operator types. `Ty.den M ν T` is the set `T` is in the
  model `M`, where `ν` gives each type variable and uninterpreted type a
  set, and each row its fields.
- `HasTy K Γ e T`: the rules by which `e` has the type `T`, its names of
  the types in `Γ`. `K s C` holds where the string `s` is of the
  uninterpreted type `C`.
- `hasTy_sound`: if `HasTy K Γ e T`, `e`'s names have values in their
  types, and `M.Need` holds of `e`, then `e`'s value is in `T`, in every
  model of TLAPS's axioms. `M.Need` says each partial operator whose value
  matters is applied where it is defined: `x \in DOMAIN f` for `f[x]`,
  `s # <<>>` for `Head(s)`. It is `False` of a form no rule types.
- `typedRows`: the rows of the standard's §6 the rules cover, by number,
  and `typedRows_typed`, that each has its type.

Not covered: operators with parameters, recursive functions,
variants' and options' operators, `Real`, and temporal operators. Nothing is claimed of
an expression that uses them.

## Modules

`import Manyanlib` imports all of these. `Manyanlib.Eval` alone builds
no proofs.

| Module | Gives |
|---|---|
| `Manyanlib.Syntax` | `parseExpr`, `parseModules`, `parseConfig`; `Expr`, `Module`, `Config`, `Val`; `Val.show` |
| `Manyanlib.Eval` | `eval`, `equal`, `evalString`; `Outcome` |
| `Manyanlib.Load` | `load` |
| `Manyanlib.Check` | `check`, `Result`, `Verdict`; `proofReport` |
| `Manyanlib.Semantics` | the trusted specification: `Model`, `Moment`, `consistent` |
| `Manyanlib.Theorems` | `eval_sound`, `equal_sound`, `inFragment`; the `written_*` theorems |
| `Manyanlib.Types` | `Ty`, `Assign`, `HasTy`, `hasTy_sound`; `typedRows`, `typedRows_typed` |

## Stability

The names in the `Manyanlib` namespace are the API, kept from release to
release. `Manyanlib.Ref.*` is the implementation behind them, which
changes between releases: use only the names above.

## Building from source

```sh
lake build     # Manyanlib, the proofs, and .lake/build/bin/manyan-sem
lake test      # ManyanlibTest, a client that uses only the API
make test-sem  # manyan-sem's tests (tests/ref), and the proofs
```

## See also

- [Checking a model checker against TLA⁺](reference.md): `manyan-sem` as
  a program, checking another checker's counterexamples.
- [TLA⁺ or TLC: -strict](manual.md#tla-or-tlc--strict): where Manyan
  gives Manyanlib's answer instead of TLC's.
- [lean/README.md](../lean/README.md): the reference semantics in depth,
  and what it does not cover yet.
