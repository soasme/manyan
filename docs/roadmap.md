# Roadmap

Manyan aims to be the TLC people run every day. It should give the same answers
and the same output, start instantly, need nothing installed, and be easy to
embed. Past that, it can check what TLC cannot: TLA⁺ that TLC leaves out,
and properties that are not TLA⁺-shaped, opt-in, on the same core.

The goals come in order. A later goal never costs an earlier one.

## 1. Same as TLC

Every other goal relies on people trusting a result from Manyan as much as one
from TLC.

- Run the specs of [tlaplus/Examples](https://github.com/tlaplus/Examples)
  against TLC (`make full-bench`) and publish how many give identical
  output ([full benchmark](fullbench.md)). Each spec that differs becomes
  a test in `tests/spec`, then a fix. The goal is all of them.
- Keep passing [tlaplus/model-checker-hardening](https://github.com/tlaplus/model-checker-hardening):
  since 0.18.0 Manyan agrees with TLC on all 2000 entries of its pbt
  campaign. A campaign on a local build is a regular check before each
  release, and each entry that differs becomes a test, then a fix.
- Check and pass [tlaplus/ValidationTestSuite](https://github.com/tlaplus/ValidationTestSuite),
  TLC's qualification suite for ISO 26262 and other safety-critical use:
  tests made from pairwise combinations of over 100 features of a subset
  of TLA⁺. Run what it generates with Manyan in TLC's place, with one
  worker, two and all, and with `-symbolic` in Apalache's, and publish
  how many pass, as the full benchmark does. Each difference becomes a
  test in `tests/spec`, then a fix, but for those its `explanation.yaml`
  accepts of TLC. It pins TLC 1.7.2, where the oracle is 1.8.0.
- The [manual](manual.md#limitations) lists the gaps left by decision,
  each with its reason; one is reopened when a specification needs it.
  Its known gaps are to be closed. Two differences are TLC's threads'
  timing and stay: the order of `Print` output in a simulation that
  stops early, and the counts after an error stops a simulation, as
  TLC's worker runs on until stopped (the runners keep those lines but
  for their numbers).
- Follow new TLC releases: re-pin the oracle and re-bless the tests that
  changed.
- Give TLC's counterexample to a temporal property. Of 1200 random graphs
  `tests/fuzz.py live` makes on seeds 7, 11, 13 and 17, each checked with
  the same random `-fp`, all but one print what TLC prints, that one by
  a blank line before an error ([known gap](manual.md#limitations)).
  Manyan orders a state's successors as TLC's table of them does, by
  TLC's fingerprints, checks
  the properties as TLC does, by its possible error models, and builds
  TLC's tableau of particles. A simulation searches its behavior as
  TLC's `LiveCheck1` does, and prints the lasso it finds where TLC
  prints the behavior's first states.
- Check Manyan against the semantics of TLA⁺, not only TLC: `make
  fuzz-prove` asks TLAPS to prove the value Manyan prints, `make
  fuzz-ref` compares it with `lean/`, a reference semantics in Lean 4,
  and `make fuzz-model` Manyan's verdicts, counts and traces; `lean/`
  proves that its computable oracle agrees with the classical one, and
  that its evaluator respects `=` for values with nothing kept
  unevaluated, and for sets kept unevaluated in membership, `=`,
  `\subseteq`, quantifiers, `CHOOSE`, `IsFiniteSet` and `Cardinality`
  between two such sets, or one and the enumeration of its atoms; the
  definition has values of different kinds apart, `=` transitive among
  sets kept unevaluated, `e = e` for any `e`, and answers that do not
  change with depth. Next: `e = e'` for `e'` written otherwise, a
  definition that decides membership in sets of sets (`\A x \in SUBSET
  Nat : P`, which needs a recursion without end to be `undef`), and
  a relation between values written differently beyond one level of
  nesting (done: sets of sets of atoms and functions from atoms,
  `mem_twins`, `choose_twins`, `equal_fcn_twin`; the evaluator by
  induction for a fragment of sets of atoms however written: literals,
  `\cup`, `\cap`, `\`, set filter and map, `=`, `\in`, `\subseteq`,
  Boolean operators, `\A` and `\E`, integer arithmetic, `<`, `<=`, `>`,
  `>=`, `a..b`, `IF`, `LET` and definitions with or without arguments,
  functions from atoms to values of any kind, records and tuples, with
  `f[a]`, `DOMAIN`, `EXCEPT` and `=`, recursive functions to a plain
  kind (atoms, Booleans, sets of a plain kind) or to functions to one
  the body builds enumerated (tuples, records, `EXCEPT`; not yet to
  functions kept unevaluated),
  sets of any kind (sets of sets and of functions, at any depth:
  literals, `\cup`, `\cap`, `\`, filters and maps) with `\in`, `=`,
  `\A`, `\E` and `CHOOSE` over them, denotations by kind (`Den`);
  `Frag.good`, by induction on a level, a depth and the expression, and
  `Frag.twins`)
  (`make fuzz-ref` tests them with twins of each expression written
  otherwise).
- Model more of Manyan's algorithms in `tests/tla`, such as symmetry, and
  fuzz what the models cannot reach. The parallel search, the slicing of
  Init, the search for a fair cycle, the tableau, level checking and
  canonical formatting have models.

## 2. Fast where TLC is slow

- Most specs are small or medium and get checked again after every edit.
  They should finish in milliseconds, fast enough to check on save, in a
  pre-commit hook or in CI.
- Large models should fit in less memory per state, and state spaces
  larger than RAM should check at disk speed. `-metadir` maps the
  states, their records and liveness's steps from files, and keeps the
  fingerprint set as TLC's `DiskFPSet` does: the latest fingerprints in
  `-fpmem`'s share of the memory, the older ones in a sorted file. Under
  a Linux cgroup's limit without swap, PaxosCommit (1.32M states, 164 MB
  in memory) is killed under 100 MB without it; with it, on a 4-core
  Linux, it checks in 68 s uncapped, 74 s under 50 MB, 109 s under
  30 MB and 250 s under 20 MB. Still in memory, in order of what to move
  next:
  - A temporal property's check. Its product with the tableau, the
    lists of each state's nodes, the cache of its conditions and its
    arrays of an element per state are in files with `-metadir`, as the
    states and steps, and with one worker the nodes' search fields and
    the search's stacks too. Of 823K states, `[]<>P` under fairness
    checks under a 45 MB limit with one worker in 17 s, as without a
    limit, and under 30 MB in 364 s; under 110 MB with four. Of 5.76M
    states (8 processes), under 200 MB in 191 s, 127 s without a limit.
    Still in memory: with workers,
    each worker's copy of the search fields (16 bytes a node) and stacks
    (12), and the pages of the checker's heap it writes; the decoded
    states, up to a sixteenth of the memory.
  - The values states share, interned once (`vals`), which TLC does
    not share: each of its states holds its own.
  Done, unreleased: without a temporal property, the states expanded
  leave the store's file as TLC's `DiskStateQueue` lets them go, and a
  trace rebuilds them from each state's fingerprint and predecessor, as
  TLC's `TLCTrace` does: of 823K states (bench/counters), the peak
  resident memory is 36 MB, where it was 59.
  Limits: up to 2^29 states (the fingerprint set's slots are 30 bits),
  and each spill rewrites the whole file, as TLC's does, so a table far
  smaller than the states costs time quadratic in them.
- Checking should scale with cores, liveness checking included.
- Since 6c39f84 liveness evaluates every condition of the properties and
  fairness on every state and step after the search, as TLC does as it
  expands each state, so an error there is TLC's. It is more than the
  check needs, which evaluated only what its search reached, and the
  workers share it: on a 4-core Linux, AllocatorImplementation takes
  2.5s with one worker where it took 1.7s. What it costs is the
  evaluations, which TLC makes too: 122 ENABLED a state there, 108 of
  them the fairness of each of 36 messages. Decoding the states again is
  1% of it, so evaluating them in the search would not save it; making
  each evaluation cheaper does.
- A speedup is kept with its measure in its commit and the changelog,
  and no regression in `bench/quick.sh`; `docs/benchmark.md` is measured
  again at each release, and a regression there stops it.

## 3. Embeddable

- Make `manyan.h` a stable C API: load a spec, check it, and walk the result
  without parsing printed text.
- Build bindings on that API: Python first, then an editor or language
  server integration.
- Done in 0.14.0: the executable on PyPI, a WebAssembly build on npm, and
  a browser playground that checks a pasted spec with nothing installed.

## 4. Beyond TLC

Everything here is opt-in, by an option or a module of Manyan's own, and
never changes what a spec TLC can check prints. Each needs an oracle as
TLC is for goal 1: another tool, a proof, or a spec TLC checks that means
the same.

A checker for any checker: `ref`, from `lean/`, checks a counterexample
TLC, Apalache, Quint or Manyan prints against what TLA⁺ means, and finds
a small model's verdict, with proofs ([reference.md](reference.md)).
Left: a proof that the tableau decides temporal properties, a proof that
the search's keys tell states apart (`Sys.Cong`), and a successor generator,
so that a model needs no universe.

TLA⁺ that TLC does not check:

- **Unbounded models.** A variable over `Nat` with no constraint, a
  quantifier over an infinite set that is only tested for membership. The
  symbolic engine bounds the steps; past it, k-induction or IC3 over the
  same encoding can prove an invariant of every reachable state, and
  report a counterexample of any length.
- **Reals.** The Reals module's operators, exactly: rationals for `+`,
  `-`, `*` and `/`, and real arithmetic in the symbolic engine's solver.
- **`\EE` and `\AA`.** Temporal quantification hides a variable. On a
  finite model `\EE x : F` is the projection of F's automaton, so a
  property with a hidden variable is checked without a refinement mapping
  to write.
- **`-+->`.** An assumption/guarantee spec: M holds one step longer than
  E has. Its safety parts check on prefixes, as invariants of the product
  with E's automaton.
- **Temporal formulas past TLC's fragment,** as `<><<A>>_v` and any nesting
  of `[]`, `<>` and actions: a tableau for the whole of TLA's temporal
  logic, with TLC's output where TLC checks the formula.

Properties that are not TLA⁺-shaped, in spec languages that make them
first-class, on the state graph the search already builds:

- **Reachability.** "From every reachable state a reset can still be
  reached": branching-time operators, as CTL's `AG EF`, which TLA⁺, a
  linear-time logic, cannot state. Checked in time linear in the graph,
  with a path as the witness.
- **Probability.** Actions that choose with weights make a Markov chain
  or decision process: the probability of reaching a state, the expected
  steps to it, exactly, in rationals. Oracle: PRISM or Storm.
- **Hypersafety.** Properties of pairs of behaviors, as noninterference
  or determinism: the product of the graph with itself, and HyperLTL's
  fragment for which that is enough.
- **Graph primitives.** Graphs as values, with paths, reachability,
  components and cuts computed in C, where the Graphs module defines
  them by set comprehension.
- **Real-time actions.** Clocks, guards and deadlines with dense time,
  checked by zones as timed automata are, where TLA⁺'s `now` must be
  made finite for TLC. Oracle: UPPAAL.

The core's API (goal 3) is where they meet: a language compiles to states,
actions and the properties the core checks, as tanny's models of Rust and
TypeScript code already do through `manyan.h`.

## Next: 0.22.0

0.20 followed TLC 1.8.0 to 40a7882 and read `@` as TLA⁺ and SANY do:
`@'` is `(f[d])'`, in model checking and `-symbolic`, and `@` is of the
level of the function it updates.

1. **Liveness on every core.** 0.20.4 has the workers evaluate a lone
   error model's `<>[]` conditions on a large product; unreleased, they
   also evaluate the conditions after the search, which since 6c39f84
   are all that TLC evaluates, and compute the states' TLC fingerprints
   and the order of their steps ([optimizations](optimizations.md)).
   Left on one process: building the product, its nodes' search and
   lookup, and the search of a lone error model's components. At N = 7
   with `[]<>(token = 0)`, of 5.7s with four workers, building takes
   about 1.2s, a third of it the kernel zeroing the product's new pages,
   and the search 0.9s. Both keep TLC's order, so moving them takes a
   product whose nodes the workers can make, and a search that finds
   whether a component is accepted without it, the one process then
   searching again, as TLC, only for a counterexample. Set aside until
   a spec needs it: a redesign of the core for about a third of that
   check, where Manyan is already over 20 times faster than TLC on the
   liveness bench.

2. **Integers past 32 bits, opt-in** ([#48](https://github.com/soasme/manyan/issues/48)),
   unreleased: `-integers 64`, for tanny's models of Rust and TypeScript
   code, whose `u32`, `i64`, `u64` and `number` go past TLC's 32 bits.

3. **State spaces past memory.** With `-metadir`: each worker's search
   fields and stacks of a temporal property's check in a file of its
   own; the fingerprint file in runs merged as they grow, not rewritten
   whole at each spill; more than 2^29 states. Done, unreleased.

4. **The reference semantics.** In `lean/`: `e = e'` for `e'` written
   otherwise, membership in sets of sets (`\A x \in SUBSET Nat : P`), and
   recursive functions to functions. Unreleased: recursive functions to
   functions the body builds enumerated (a tuple, a record, an `EXCEPT`);
   left, functions kept unevaluated, `e = e'` and sets of sets, which
   change `sem` itself ([lean/README.md](../lean/README.md)).

5. **Trace validation.** Log events from the real system and check the
   log against the spec, as MongoDB, Azure CCF and etcd/raft do: Manyan
   checks that some behavior of the spec explains the trace, from
   ndjson or ITF, and prints the first event none explains. Done,
   unreleased: `-validateTrace`.

6. **Model-based tests.** Tests from the spec's state graph, as
   Modelator and Apalache's MBT do: behaviors that reach a test
   predicate, written as ITF, and in Python and JavaScript an API as
   Quint's and Modelator's, offline (replay each ITF trace on the
   system under test) and online (step the spec with the system,
   choosing among the enabled actions, constrained by what the system
   did). Done, unreleased: `manyan.h`'s exploration, Python's
   `manyan.mbt` and JavaScript's `Model`.

7. **`-mcp`.** An MCP server over stdio exposing what Manyan checks:
   parse, check and simulate a spec, validate a trace, generate tests.
   Done, unreleased: `manyan -mcp`, with a loaded model to step too.

## Considering

- **TLAPS.** Check proofs as TLAPS does, conformant with tlapm. It is a lot
  of work. Manyan already parses and resolves proofs as SANY; next would come
  the obligations, which `tlapm -N --toolbox 0 0 --printallobs` prints
  without proving, so they can be tested against it as TLC's output is. The
  provers are the most work: Z3, Zenon and LS4 are each a project of their
  own, and Isabelle is out of reach in C.

## What stays

- The core language in one C file and one header, and the operators TLC
  computes in Java in another pair, on the core's API; no dependencies.
- Every expected output comes from TLC, unless TLA⁺'s semantics says
  TLC's verdict is wrong: then the semantics wins, and the manual says
  where. How a result is printed stays TLC's.
- With any number of workers, the output is identical to a one-worker run.
- An improvement over TLC that changes the output, such as a clearer error
  message, is opt-in. The default output stays TLC's.
