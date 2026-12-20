# Roadmap

Manyan aims to be the TLC people run every day. It should give the answers
TLA⁺ means and the output people know from TLC, start instantly, need
nothing installed, and be easy to embed. Past that, it can check what TLC
cannot: TLA⁺ that TLC leaves out, and properties that are not TLA⁺-shaped,
opt-in, on the same core. And with `lean/` (`manyan-sem` and `manyanlib`),
it grows into a foundational verification framework for TLA⁺: one
specification language, one formal semantics, and multiple verification
strategies, from explicit and symbolic model checking to invariant
synthesis and Lean-checked proofs.

The goals come in order. A later goal never costs an earlier one.

## The oracles

What a specification means is decided by `manyan-sem`, the reference semantics
of TLA⁺ in Lean 4 (`lean/`, [reference.md](reference.md)), not by TLC or
Apalache. A verdict, a count of states or a counterexample is right when
`manyan-sem` says so; `manyan-sem` answers `unknown` rather than guess, and its proofs
are what make it worth trusting.

What Manyan prints is decided by its [Output
Specification](standards/output.md): the messages, their order, the
traces and the exit statuses. It begins as TLC's output, so that people
and tools that read TLC read Manyan, and may change where TLC's is wrong
or unclear.

TLC and Apalache are cross-checks and guides. Running them on the same
specifications finds where Manyan, `manyan-sem` or they are wrong; a difference
is settled against TLA⁺'s semantics, and one that stays is written down.

## 1. Right, and known where it differs from TLC

Every other goal relies on people trusting a result from Manyan as much as one
from TLC. Its answers are checked against `manyan-sem`; its output against TLC
until the output specification, then against that.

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
  accepts of TLC. It pins TLC 1.7.2, where Manyan is cross-checked with 1.8.0.
- The [manual](manual.md#limitations) lists the gaps left by decision,
  each with its reason; one is reopened when a specification needs it.
  Its known gaps are to be closed. Two differences are TLC's threads'
  timing and stay: the order of `Print` output in a simulation that
  stops early, and the counts after an error stops a simulation, as
  TLC's worker runs on until stopped (the runners keep those lines but
  for their numbers).
- Follow new TLC releases: re-pin the TLC jar and re-bless the tests that
  changed.
- Give TLC's counterexample to a temporal property. Of 1200 random graphs
  `tests/fuzz.py live` makes on seeds 7, 11, 13 and 17, each checked with
  the same random `-fp`, all print what TLC prints (TLC 1.8.0 at 5e4bb0c).
  Manyan orders a state's successors as TLC's table of them does, by
  TLC's fingerprints, checks
  the properties as TLC does, by its possible error models, and builds
  TLC's tableau of particles. A simulation searches its behavior as
  TLC's `LiveCheck1` does, and prints the lasso it finds where TLC
  prints the behavior's first states.
- Check Manyan against the semantics of TLA⁺, not only TLC: `make
  fuzz-prove` asks TLAPS to prove the value Manyan prints, `make
  fuzz-sem` compares it with `lean/`, a reference semantics in Lean 4,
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
  (`make fuzz-sem` tests them with twins of each expression written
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
  30 MB and 250 s under 20 MB. Without a temporal property, the states
  expanded leave the store's file as TLC's `DiskStateQueue` lets them
  go, and a trace rebuilds them from each state's fingerprint and
  predecessor, as TLC's `TLCTrace` does: of 823K states (bench/counters),
  the peak resident memory is 36 MB. The fingerprint file is runs merged
  as they grow, and holds up to 2^31 states. The values states share are
  kept once, in a file of the run (`vals`), as the states are; the table
  that finds them stays in a sixteenth of the memory, and a value met
  past it is kept whole with its state. Interning keeps a value only
  while that saves more than it costs, so the table holds far fewer
  values than there are states: of 2.1M states with 65,536 values of a
  variable met 32 times each, 16,384. Still in memory:
  - A little of a temporal property's check. Its product with the
    tableau, the lists of each state's nodes, the cache of its
    conditions, its arrays of an element per state, and each worker's
    search fields and stacks are in files with `-metadir`, as TLC keeps
    its behavior graph on disk. Of 823K states, `[]<>P` under fairness
    checks under a 45 MB limit with one worker in 17 s, as without a
    limit, and under 30 MB in 364 s; under 110 MB with four workers in
    15.2 s. Of 5.76M states (8 processes), under 200 MB in 191 s, 127 s
    without a limit. Still in memory: the pages of the checker's heap it
    writes, and the decoded states, up to a sixteenth of the memory.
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
`manyan-sem` is for goal 1: another tool, a proof, or a spec TLC checks that means
the same.

A checker for any checker: `manyan-sem`, from `lean/`, checks a counterexample
TLC, Apalache, Quint or Manyan prints against what TLA⁺ means, and finds
a small model's verdict, with proofs ([reference.md](reference.md)).
Left: a proof that the tableau decides temporal properties, and one
that enumerating an action's states leaves none out.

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

## 5. Verification and proofs, in Lean

Make Manyan a foundational verification framework for TLA⁺, unifying:

- High-performance explicit and symbolic model checking.
- Automated invariant discovery and inductive verification.
- Machine-checked proofs of safety, liveness, and refinement.
- Interactive theorem proving powered by Lean.
- A reusable library of formalized TLA⁺ semantics (`manyanlib`).

One specification language, one formal semantics, multiple verification
strategies. A model check covers one finite configuration; a proof covers
every one: any number of processes, any quorums, logs and counters over
`Nat`.

The goal for `manyanlib` is to become the best TLA⁺ library in Lean, held
to the same bar as `mathlib`, `cslib`, `physlib`, `SciLean`, and
`numlean`: idiomatic and composable Lean APIs, thorough lemma coverage
over TLA⁺'s logic and standard modules, strict axiom hygiene (no axioms
beyond Lean's core three), and ergonomics that serve both interactive
proving and proof automation.

What exists: `lean/Manyanlib/Ref/Spec` ports TLAPS's own logic, Isabelle/TLA⁺, and
proves it consistent (`Spec/Models.lean`); lemmas of every model of it
are proved there already (`Peano`, `Arith`, `Tuples`, `Card`). `manyan-sem proof`
says a finite verdict holds in every model of those axioms, for that
configuration only. So the prover and the checkers share one formal
semantics from the start. Manyan parses and resolves proof syntax as SANY
does, and `-fmt` and `-lint` handle proofs.

In order:

1. **Semantic API.** Provide user-facing `Spec`, `Action`, `Invariant`,
   and `Entails` abstractions over `lean/Ref/Spec`, turning the formalized
   TLA⁺ semantics into `manyanlib`—a reusable, idiomatic Lean library
   rather than an internal oracle alone.
2. **Deductive Verification.** Implement inductive proofs and safety proof
   rules on that API, generating Lean theorems directly over `Spec.Model`
   with the meaning of the module they come from (`EXTENDS`, `INSTANCE`,
   `DEF`, `USE`, `HIDE`).
3. **Proof Automation.** Develop TLA⁺-specific tactics integrating Lean's
   `simp`, `grind`, `omega`, and SMT (such as `lean-smt`) on the untyped
   encoding; each discharged step is a proof Lean's kernel checks, never a
   solver's word. Steps left unproved remain open for interactive theorem
   proving in Lean.
4. **Invariant Synthesis.** Use Manyan to find counterexamples—including
   counterexamples to induction (CTIs)—and combine CTI-guided refinement,
   IC3/PDR, and AI to discover inductive invariants automatically.
5. **Temporal Proving.** Implement TLA's `WF1`, `SF1`, leads-to (`~>`),
   and refinement proof rules as theorems of the semantics (alongside
   TLA1, TLA2, INV1, and the lattice rule; Lentil's are worth borrowing),
   so liveness and refinement are proved for every model, not checked on
   one.

Oracle: `tlapm`, on the proofs of tlaplus/Examples and TLAPS's library. A
proof accepted here and rejected by `tlapm`, or the reverse, is settled
against the logic, as a difference with TLC is. What a proof rests on is
Lean's kernel, its three axioms and the trusted spec; nothing else.

`manyan-sem` and `manyanlib` stay separate from the C checker: the core
keeps its one C file and no dependencies. Provers are not rebuilt (Zenon,
LS4, Isabelle); where Lean's tactics fall short, a solver's answer is
checked, not trusted.

## Next

1. **An output specification.** Done: version 0.1
   ([output.md](standards/output.md)) says what Manyan prints for each
   outcome of each mode. The tests' expected outputs are blessed from
   Manyan; TLC and Apalache cross-check them, and a test where their
   verdict is wrong says why in a `semantics:` line, where the runners
   require them to differ (§12).

2. **Liveness on every core.** The workers evaluate a lone error model's
   `<>[]` conditions on a large product, and the conditions after the
   search, which since 6c39f84 are all that TLC evaluates, and compute
   the states' TLC fingerprints and the order of their steps
   ([optimizations](optimizations.md)).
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

3. **Values past memory.** Done in 0.29.1: with `-metadir` the values
   are in a file of the run, and the table that finds them stays in a
   sixteenth of the memory (goal 2).

4. **The reference semantics, every answer a theorem.** Each answer
   of `manyan-sem` (`manyan-sem model`, `manyan-sem trace`, `manyan-sem validate`, a value) proved
   TLA⁺'s meaning in every model of TLAPS's axioms, or saying it is not.
   What is left is listed in [lean/README.md](../lean/README.md)
   ("Checked, not proved"). In order of risk to a verdict:
   1. Flattening `EXTENDS`, `INSTANCE` and `LOCAL` proved, against
      `INSTANCE`'s meaning (Specifying Systems §17.8) added to the
      trusted spec, reviewed before it lands.
   2. The parser: a proved printer and parser that read back each
      other, or modules read from SANY's syntax tree.
   3. Reading traces (TLC's text, ITF) and the configuration.
   4. `undefined` as a theorem: two models that give the value apart.
   5. The fragment: functions over a domain left unevaluated, operators
      given operators, `\cdot`, `SYMMETRY`, lassos through states
      outside a `CONSTRAINT`, `ENABLED` with a universe, TLC's and the
      community modules' operators.
   Not a gap: an `unknown` (several `CHOOSE`
   witnesses, `\A x \in SUBSET Nat : P`) stands. Slow is not wrong:
   CoffeeCan100's constant set built per state is a cost.

5. **The search on every core.** The workers expand a level's states,
   but the one process merges every successor they find, in order, so
   a large model gains little past a few workers: in December 2026, of
   tlaplus/Examples on an M-series laptop, eight workers took 338 s
   where one took 363 s; MCKVSSafetyMedium (17.2M states) 150 s where
   one took 227 s. To keep TLC's counts, order and first violation
   without that merge: one seen table the workers share, by
   compare-and-swap; each new state with its position, its parent's
   index in the level then its own among the parent's successors, the
   least kept where several find it; the level's new states sorted by
   position once it is done, which is one process's order; a violation
   cutting the level at the least position. Init's slices the same way.
   Measured in December 2026 on an Apple M2 (4 performance and 4
   efficiency cores, under other load): at eight workers the one process
   spends 70–80% of its time expanding batches as a worker does, the
   merge itself (merge_level, merge_found, add_record) 5% of it on
   MCBoulanger and 18% on MCKVSSafetyMedium, emptying the claim table
   between parts 3% and 11% (emptied by every process at once, it was no
   faster: 102.5 s against 101.5 s). What bounds the speedup is the work
   per state, which doubles from one worker to eight (MCBoulanger: 25 s
   of CPU with one, 50 s with eight; 30.8 s, 12.6 s and 9.3 s with one,
   four and eight). Set aside until a machine with more cores of one kind
   shows the merge bounding it.

6. **A type annotation standard.** `-typecheck` reads Apalache's
   `@type:` and `@typeAlias:` comments and checks them as Snowcat 0.63.0
   does, so what an annotation may say, where it goes and what a type
   means are Apalache's, in its ADRs and its code. Write them down as
   `standards/types.md`, the third standard beside
   the [Standard](standards/tla2.md) and the [Output
   Specification](standards/output.md):
   - **Syntax.** Where an annotation goes (before a `CONSTANT`, a
     `VARIABLE`, an operator, a `LET` and a `RECURSIVE` definition), the
     grammar of types (`Int`, `Bool`, `Str`, uninterpreted types, sets,
     sequences, functions, tuples, records and variants with rows,
     operators, type variables) and aliases. Version 0.1 is Apalache
     0.63.0's Type System 1.2, so an annotated spec checks in both;
     where Manyan differs, the standard lists it, as output.md §12 does.
   - **Meaning.** Each type is a set of TLA⁺ values, defined in
     `manyanlib`, so `x : T` means `x \in T`, and a spec's `TypeOK` follows
     from its annotations. That a well-typed operator, given values of
     its argument types, gives a value of its result type or is
     undefined is a theorem in Lean, not a property of the checker.
   - **Oracles.** Apalache's 71 type checking tests for which specs are
     well typed; `manyan-sem` for what a type means.
   - **Annotations are comments.** They never change what TLC checks or
     what Manyan prints without `-typecheck` or `-symbolic`.
   - **Uses.** `-symbolic`'s encoding, a fixed layout for a GPU kernel
     (Considering), tanny's models of Rust and TypeScript types, and
     proofs that start from the types instead of an invariant.
   It changes by a new version of itself, never by a new version of
   Apalache.

7. **Modules from a jar.** A `-DTLA-Library` entry that is a `.jar` or
   `.zip` is searched for modules as a directory is, its top-level
   `.tla` entries only, so `CommunityModules-deps.jar` is passed as TLC
   has it on its class path, not unzipped first (#135). Specular's
   Manyan backend unzips it today.

## Considering

### GPU model checking

Projects such as [warpspec](https://github.com/praveenperera/warpspec)
(compiling a typed, bit-packed subset of TLA⁺ to CUDA/PTX) and
[spock](https://github.com/leostera/spock) (compiling specifications to
PTX and Metal alongside CPU and SMT) show that explicit-state BFS on a
GPU can explore large finite state spaces far faster than CPU execution.
Manyan can explore whether a GPU backend improves results on large checks.

GPUs favor fixed-size, bit-packed states, flat transition kernels and a
lock-free visited table in device memory. General TLA⁺ has dynamically
typed values, nested sets and functions, and temporal properties, so a
GPU pass would target a bounded finite-domain safety fragment (invariants
and deadlocks), leaving liveness, dynamic values and state spaces larger
than device memory on the CPU. Small and medium specs also cannot pay
kernel-compilation latency.

Worth exploring, in order:

1. **Measure the ceiling first.** Benchmark a prototype GPU kernel (Metal
   on Apple Silicon, CUDA where available) on one or two large finite
   models Manyan already tracks (`PaxosCommit`, `MCKVSSafetyMedium`)
   against multi-core CPU search once item 5 of Next removes the
   single-process merge, including compile and transfer cost and where
   device memory runs out.
2. **Fixed-layout fragment and code generation.** Infer fixed bit-widths
   for variables whose domains are finite and statically bounded (from
   `Init`, `TypeOK` or constants), and emit GPU kernels for `Next` and
   safety invariants from the lowered forms `-jit`
   already builds. Fall back to the CPU whenever a spec leaves the
   fragment or outgrows device memory.
3. **Exact output and trace replay.** Match one-worker distinct and
   generated counts and the same counterexample trace, recording parent
   indices on the device and replaying the failing path on the CPU, with
   `manyan-sem` and TLC as cross-checks.

Linking a GPU SDK into the core binary breaks the one C file, no
dependencies rule. A GPU backend belongs behind an opt-in flag that emits
kernels and uses the platform toolchain or driver at run time (as `-jit`
calls `cc` and `dlopen`), or as a separate backend on `manyan.h`, never
changing default CPU results.

### Distributed state checking

TLC's distributed mode (a coordinator dispatching states to worker nodes
across machines, with partitioned fingerprint sets) targets state spaces
that outgrow a single machine's cores, RAM or disk. Manyan can explore
multi-machine checking for models where one machine is no longer enough,
even with `-metadir` and multi-core search.

On one machine, Manyan forks workers that share interned strings, values
(`vals`) and the seen table through `mmap`. Across machines, states must
travel self-contained without shared intern IDs, and deduplication
crosses the network. Network latency and serialization hurt small and
medium specs, while global state (`TLCGet`/`TLCSet` registers, `Print`,
liveness's behavior graph) and exact single-worker ordering add
coordination cost. A distributed mode therefore fits large safety checks
(invariants and deadlocks) first, alongside trivially parallel
simulation (`-simulate` with distinct seeds or arils).

Built in 0.29.0, as TLC's server and workers: `-coordinator PORT` takes
workers that join (`manyan -join HOST:PORT`), sends them the model, and
merges in order the successors they find of batches of a level, keeping
the one fingerprint set itself; each worker holds a copy of the
fingerprints, sent with each batch, and sends back only states it does
not know to be seen ([manual](manual.md#workers-on-other-machines)). The
output is one process's; the spec tests pass with every level sent to
workers (`tests/distributed.py`). Left, in order:

1. **Measure on machines apart.** Where a coordinator's merge, its
   fingerprint set and the network bound it, against `-workers` on one
   large machine. On one (an M2 of 4 performance cores, under load),
   MCBoulanger with 4 workers joined takes 13.9 s, `-workers 4` 12.8 s:
   the coordinator waits on the workers half its time, and spends the
   rest decoding each new state and checking its fingerprint.
2. **A partitioned fingerprint set.** Each worker owning the
   fingerprints of a range, so neither the coordinator nor each worker
   holds them all, and a worker's successors go to their owners.
3. **Liveness** with workers that join: the behavior graph's edges sent
   back with the states. (`-checkpoint` and `-recover` work with them
   since 0.29.0.) Not simulation, by decision (December 2026): one
   process draws each behavior from where the last one's draws ended, a
   point known only as it ends, so behaviors drawn on many machines are
   not one process's, as "What stays" requires; TLC's workers each draw
   from a stream of their own.

Pulling an RPC or cluster framework into the core breaks the one C file,
no dependencies rule: the workers use plain POSIX sockets, behind
opt-in options, never changing what a check without them prints.

## What stays

- The core language in one C file and one header, and the operators TLC
  computes in Java in another pair, on the core's API; no dependencies.
- A verdict is TLA⁺'s, as `manyan-sem` decides it; TLC and Apalache are checked
  against it too, and where they differ the manual says so.
- How a result is printed is the output specification's (TLC's until it
  exists). It changes deliberately, by a new version, never by accident.
- With any number of workers, the output is identical to a one-worker run.
