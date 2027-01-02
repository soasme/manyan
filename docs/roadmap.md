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

## The next two releases

Both releases below are out ([CHANGELOG](../CHANGELOG.md)). Not all that is
listed here shipped in them: what is still open is in the
[milestones](https://github.com/soasme/manyan/milestones).

**0.35.1** is cleanup after 0.35.0
([milestone](https://github.com/soasme/manyan/milestone/1)):

- Trace validation of etcd/raft's whole log, where time and memory still grow
  faster than the trace ([#169](https://github.com/soasme/manyan/issues/169)), and `IOUtils`' `TXT` serialization ([#168](https://github.com/soasme/manyan/issues/168)).
- `ENABLED` inside an `INSTANCE` as Specifying Systems §17.8 has it, in the
  trusted specification and in the theorems that keep the meaning through
  flattening ([#170](https://github.com/soasme/manyan/issues/170)).
- An exit status of 75 where TLC gives 255 after a deep `CHOOSE` chain
  (hardening `manyan-035`, [#171](https://github.com/soasme/manyan/issues/171)).
- Proof steps whose `DEF` list names a user's operator symbol, which the
  prover leaves unread ([#177](https://github.com/soasme/manyan/issues/177)).

**0.36.0** has five parts, in this order
([milestone](https://github.com/soasme/manyan/milestone/2)):

1. **The model-checker manager.** Run another checker through a `-backend`
   flag, with the checker's build from the releases of
   [tlaplus-mc-standalone](https://github.com/soasme/tlaplus-mc-standalone)
   ([#172](https://github.com/soasme/manyan/issues/172)). Goal 7 describes it.
2. **Production traces.** Explain a failed trace ([#166](https://github.com/soasme/manyan/issues/166)), etcd/raft as an
   example that runs in CI, and a how-to ([#173](https://github.com/soasme/manyan/issues/173)), with long traces
   ([#169](https://github.com/soasme/manyan/issues/169)). Goal 6 describes it.
3. **A smaller trusted base.** `TSat` over `Den` with no fuel, a change to
   the trusted specification that is reviewed before it lands ([#175](https://github.com/soasme/manyan/issues/175)), then an
   independent recheck of every proof, with lean4checker and then nanoda
   ([#174](https://github.com/soasme/manyan/issues/174)). Goal 5 describes it.
4. **TLAPS coverage in the prover.** Diamond `EXTENDS` and the duplicate
   names that `INSTANCE` brings, operator constants ([#176](https://github.com/soasme/manyan/issues/176)), the proof steps
   that are still unread, such as `BubbleSort`'s two and `PICK` of a tuple
   ([#180](https://github.com/soasme/manyan/issues/180)), and the kernel memory of `Paxos/Voting`'s generated proof
   ([#178](https://github.com/soasme/manyan/issues/178)).
5. **Semantics without joints.** The defects FuzzTLA found most recently sit
   where two features meet: an error in `Next` with a fairness condition as
   the property ([hardening #673](https://github.com/tlaplus/model-checker-hardening/issues/673)), a `VIEW` under liveness ([#167](https://github.com/soasme/manyan/issues/167)), a
   configuration replacement `D <- E` together with `INSTANCE`
   ([#224](https://github.com/soasme/manyan/issues/224)), and the other findings of
   [hardening #673](https://github.com/tlaplus/model-checker-hardening/issues/673) to [hardening #677](https://github.com/tlaplus/model-checker-hardening/issues/677). Manyan's tests mostly cover one feature each, so
   they pass while a pair fails. The goal has four parts:
   1. **Combinatorial specs.** A spec for every pair of features across the
      groups (language, errors, properties, configuration, engine modes),
      and for triples among the risky groups, refereed by TLC. The pair
      coverage is published ([#197](https://github.com/soasme/manyan/issues/197)).
   2. **The model fuzzer, grown to the full language.** Three referees, C
      Manyan, `manyan-sem` and TLC, and automatic minimising of what they
      disagree on ([#198](https://github.com/soasme/manyan/issues/198)).
   3. **FuzzTLA in Manyan's CI.** A run every few hours, new findings filed
      as issues with the label `fuzztla`, and every past finding rerun on
      each pull request ([#196](https://github.com/soasme/manyan/issues/196)).
   4. **Prove and measure.** Which kinds of answer moved from computed to
      proved (the matrix of [lean/README.md](../lean/README.md#verification-matrix), by level), and the pair coverage
      number, in each release's notes ([#195](https://github.com/soasme/manyan/issues/195)).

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
- Partial-order reduction for deadlock and safety checks on specs with many
  independent actions. TLA⁺ has no independence relation, so it is computed
  from the variables each action reads and writes. The oracle is the same
  engine without the reduction, which must give the same verdicts. Not filed.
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
- A Quint frontend through the IR: `quint verify --backend manyan --manyan-ir`
  builds the model through Manyan's C IR instead of text, in a proof of
  concept ([frontend.md](frontend.md)). Whether to offer it to Quint is open.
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

A check that passes for want of anything to check is warned of by
`-vacuity`: a dead part of the next-state relation, an antecedent or a
`P ~> Q` that never happens, fairness never used. Left: the other
subformulas of a property.

[Hillel Wayne's challenge](https://buttondown.com/hillelwayne/archive/my-challenge-to-everyone-making-tla-model-checkers/)
to TLA⁺ checker authors asks for what TLC cannot check: `\EE`, `-+->`,
`Reals` and `RealTime`, temporal forms TLC rejects, and Andrew Helwer's
wishlist. The items below answer it where a checker can. Each is an issue
under [#149](https://github.com/soasme/manyan/issues/149). Each is opt-in, by an option or under `-strict`, so without it
Manyan prints TLC's output as before. `manyan-sem` is the oracle: a feature is done when it
and Manyan agree on a generated corpus of small models, and one that
disagrees with TLC on a formula TLC accepts does not ship. Each works with
`-workers`, `-jit`, `SYMMETRY`, `VIEW` and the IR, or says which it refuses.
What is infinite or proof-shaped goes to the prover (goal 5), and the
checker's refusal says so.

TLA⁺ that TLC does not check:

- **Unbounded models.** A variable over `Nat` with no constraint, a
  quantifier over an infinite set that is only tested for membership. The
  symbolic engine bounds the steps; past it, k-induction or IC3 over the
  same encoding can prove an invariant of every reachable state, and
  report a counterexample of any length.
- **Reals.** The prover gives `Reals` and `RealTime` their meaning, with proof rules where a
  lower and an upper bound on a step turn a liveness claim into a safety one;
  the checker keeps TLC's error and points to it ([#159](https://github.com/soasme/manyan/issues/159)).
- **`\EE` and `\AA`.** Temporal quantification hides a variable. On a
  finite model `\EE x : F` is the projection of F's automaton, so a
  property with a hidden variable is checked without a refinement mapping
  to write. `-strict` does it for a safety `F` over a small finite domain
  of the hidden variable ([design](ee-design.md), with its cost; [#154](https://github.com/soasme/manyan/issues/154)); liveness
  under `\EE` is not planned, refinement mappings with auxiliary variables
  serve there. Left: `\EE` in `manyan-sem` ([#150](https://github.com/soasme/manyan/issues/150)).
- **`-+->` with liveness.** `-strict` checks `F -+-> G` of safety `F` and
  `G`; a machine-closed `G` with fairness would check as its safety part
  and `F => G`. The exact reading for formulas that are not safety is decided in Lean ([#152](https://github.com/soasme/manyan/issues/152)).
- **Refinement with mappings.** `Spec2 => \EE v : Spec1` is proved by a
  refinement mapping, and where none exists, history, stuttering or prophecy
  variables added to `Spec2` make one exist. Check `Spec2 => Spec1` under a
  mapping, help add the auxiliary variables with a check that each is sound,
  say which kind a failing mapping probably needs, and explain a failure:
  which `Spec1` variable differs, in which state, and which `Spec2` action
  took the step. The Lean proof rules cover every N, not one instance, and
  print the mapping so TLC rechecks it ([#155](https://github.com/soasme/manyan/issues/155)).
- **Liveness under symmetry.** A cycle in the quotient graph is a real cycle
  only when the permutations along it compose to the identity, so each edge
  keeps its permutation and the search unfolds until it does. Ordinal
  symmetry, where values are interchangeable only up to their order, is a
  second kind of group. This is a correctness fix where TLC can be wrong
  ([#157](https://github.com/soasme/manyan/issues/157)).
- **Refusals that point to the prover.** One table from each error kind to
  its name and pointer: proof constructs and infinite sets point to the
  prover, `\EE` and `-+->` outside their fragments to refinement mappings
  and the prover. Under `-strict` only; the default keeps TLC's message and
  exit status ([#165](https://github.com/soasme/manyan/issues/165)).
- Done for 0.35.0, with `-strict`: temporal formulas past TLC's fragment,
  `<><<A>>_v` and `[][A]_v` nested anywhere ([#151](https://github.com/soasme/manyan/issues/151)), `F -+-> G` of safety
  formulas ([#152](https://github.com/soasme/manyan/issues/152)), and `\EE` and `\AA` of a safety formula over a small
  finite hidden domain ([#154](https://github.com/soasme/manyan/issues/154)). Their oracle, `manyan-sem`,
  does not decide `\EE` yet ([#150](https://github.com/soasme/manyan/issues/150)).
- Done for 0.35.0: `-strict -lint` warns where a specification may not be machine closed
  ([#153](https://github.com/soasme/manyan/issues/153)). `-vacuity` warns of what a passing check passed for want of anything
  to check: an action never enabled, an implication whose antecedent never holds, a
  `P ~> Q` with `P` unreachable, a `WF` or `SF` condition whose action is never enabled
  ([#161](https://github.com/soasme/manyan/issues/161)). `-minimize` finds the shortest liveness counterexample and says for
  each `WF` and `SF` condition whether its action is enabled and taken in the cycle
  ([#162](https://github.com/soasme/manyan/issues/162)).

Properties that are not TLA⁺-shaped, in spec languages that make them
first-class, on the state graph the search already builds:

- **Reachability.** "From every reachable state a reset can still be
  reached": branching-time operators, as CTL's `AG EF`, which TLA⁺, a
  linear-time logic, cannot state. Checked in time linear in the graph,
  with a path as the witness. It also gives `ENABLED Next^+`, which Andrew
  Helwer's reachability note encodes as `(Spec /\ F) => []<>P` for a
  machine-closed `F`: a backward search from the `P` states, then the fairness
  part ([#156](https://github.com/soasme/manyan/issues/156)).
- **Probability.** Actions that choose with weights make a Markov chain
  or decision process: the probability of reaching a state, the expected
  steps to it, exactly, in rationals. Oracle: PRISM or Storm.
- **Statistical estimates.** `-simulate` already draws random behaviors. A
  report of how often a `_POSSIBLE` predicate or a property held, with a
  confidence bound. Not filed.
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

`manyanlib` aims to provide a machine-checked mathematical foundation for
TLA⁺, from set theory to temporal logic and executable model checking.
Its goal is to become the best TLA⁺ library in Lean, held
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
   `simp`, `grind` and `omega`, first on specs with type annotations
   ([#143](https://github.com/soasme/manyan/issues/143)). Everything is in
   Lean: no SMT solver, Isabelle or other outside prover, and each
   discharged step is a proof Lean's kernel checks. Steps left unproved
   remain open for interactive theorem proving in Lean.
4. **Invariant Synthesis.** Use Manyan to find counterexamples—including
   counterexamples to induction (CTIs)—and combine CTI-guided refinement,
   IC3/PDR, and AI to discover inductive invariants automatically.
5. **Temporal Proving.** Implement TLA's `WF1`, `SF1`, leads-to (`~>`),
   and refinement proof rules as theorems of the semantics (alongside
   TLA1, TLA2, INV1, and the lattice rule; Lentil's are worth borrowing),
   so liveness and refinement are proved for every model, not checked on
   one.

A prover's bar is higher than a checker's. It is hard to write, and it needs
a small trusted base. Lean's kernel is small, and independent kernel checkers
exist to recheck its proofs. What a green build proves today, and what it takes
on trust, is in [lean/README.md](../lean/README.md#what-a-green-build-proves).
What remains is the [plan for trust and verified results](#plan) below, which
covers a small trusted base that reads, Lean-checked certificates of the C
engines' verdicts ([#164](https://github.com/soasme/manyan/issues/164)) and the
conditions for each public claim. Besides it:

- **Counterexamples to induction.** An `-inductive` mode takes a candidate
  invariant and finds states that satisfy it and have a successor that does
  not, as a helper for step 4. The checker refutes candidates and the prover
  proves them ([#163](https://github.com/soasme/manyan/issues/163)).
- **Beyond finite models.** Unbounded `CHOOSE` and infinite quantification get
  their meaning in Manyanlib, with `CHOOSE` as Hilbert's epsilon and proof
  rules for them. The symbolic engine's unbounded `Nat` variables stay in the
  checker, because they find counterexamples to induction ([#160](https://github.com/soasme/manyan/issues/160)).
- **Compositional reasoning.** The Abadi and Lamport composition theorem
  concludes a property of the whole from each component's assumption and
  guarantee, for any number of components. It is a proof rule in Manyanlib,
  and the checker's part is to check each component against its assumption.
  Not filed.

Oracle: `tlapm`, on the proofs of tlaplus/Examples and TLAPS's library,
measured as TLAPS-Bench: the goal is that every module `manyan-sem prove`
generates builds, each step it cannot prove left open
([#269](https://github.com/soasme/manyan/issues/269)). The work is planned
in the [0.36.0](https://github.com/soasme/manyan/milestone/2) and
[0.37.0](https://github.com/soasme/manyan/milestone/4) milestones. A
proof accepted here and rejected by `tlapm`, or the reverse, is settled
against the logic, as a difference with TLC is. What a proof rests on is
Lean's kernel, its three axioms and the trusted spec; nothing else.

`manyan-sem` and `manyanlib` stay separate from the C checker: the core
keeps its one C file and no dependencies. No outside prover is called (Z3,
Zenon, LS4, Isabelle) and none is rebuilt; where Lean's tactics fall
short, a step stays open until it is split or proved by hand in Lean.

### Trust boundary

```mermaid
flowchart TB
  subgraph checked["Checked by Lean's kernel, leanchecker and one second kernel"]
    AX["TLAPS object logic<br/>Spec/Logic.lean, Spec/Den.lean<br/>Spec/Temporal.lean, Spec/Instance.lean"]
    TH["Soundness theorems<br/>ev_sound, model_invariant_holds,<br/>model_property_holds_tsem, written_*"]
    CON["Spec.consistent, Spec.fresh_exists<br/>a model exists"]
    AX --- TH
    AX --- CON
  end
  subgraph read["Trusted and read, not compared by a script"]
    THY["Isabelle/TLA+ theories of tlapm<br/>and the standard modules"]
    DOC["Specifying Systems<br/>TLC's conventions"]
    THY -. "ported by hand" .-> AX
    DOC -. "read" .-> AX
  end
  subgraph subject["Code under proof, proved sound for its fragment"]
    EV["Evaluator tie and tieFast<br/>search, tableau, enumeration"]
    CK["Fragment checkers<br/>modOk?, specOk?, invOk?"]
  end
  subgraph untrusted["No theorem, tested against SANY and TLC"]
    SRC["TLA+ source, cfg, trace text"]
    PAR["Parser, Trace reader<br/>partial functions"]
    CFG["mkWorld, mkModel<br/>SPECIFICATION split"]
    PRT["Val.show, printer, CLI"]
  end
  subgraph runtime["Trusted machine"]
    CC["Lean compiler, runtime,<br/>C compiler, OS"]
  end
  SRC --> PAR --> CFG --> EV
  CFG --> CK
  EV --> PRT
  CK -->|"premises decided at run time"| TH
  TH -->|"claim builds the proved line"| PRT
  EV -. "soundness proved" .-> TH
  CC --- EV
  CC --- PRT
  PRT --> OUT["proved, not proved, value, verdict"]
  PROD["C engine, -jit<br/>no link to Lean"]:::gap
  PROD -. "not verified, cross-checked by tests" .-> OUT
  classDef gap stroke-dasharray: 4 4
```

The boxes in the third group are the code the theorems are about. A proof that
the evaluator is sound does not make it a reference: the meaning it is sound
against is the first box, and the premises of the theorems are run by the
trusted machine.

### Plan

Each item is engineering (E) or an open research problem (R). An item with
both says which part is which. Its issue, where it has one, is named. An item
is done when all its criteria hold and `python3 tests/ref_matrix.py --check`
passes.

Recommended order: P0.1, then P0.6 and P0.3 in parallel, then P0.2, P0.4,
P0.5, P0.7. P1 semantic work (S1 to S4) can start once P0.2 lands. M1 to M4
share their premises with P0.2 and follow it. M6 is the model checker's main
theorem, and C1 is its first use. Whatever reduces the code and mathematics
trusted without a machine-checked justification comes first: P0.1 to P0.5
remove or pin trusted items, and P0.7 shrinks the list.

#### P0. Trust in the existing proofs

Goal: every claim in the tree says what its theorem says, and a change to a
trusted statement cannot pass CI unseen. Nothing here adds a construct.

**P0.1 Pin trusted statements and files (E).** Issues
[#2196](https://github.com/soasme/manyan/issues/2196),
[#2201](https://github.com/soasme/manyan/issues/2201).
- `lean/verification.json` holds the sha256 of each trusted file and the
  `statementHash` of each headline theorem. Done, by `tests/ref_matrix.py`.
- `make test-sem`, which `lean.yml` runs, runs `python3 tests/ref_matrix.py
  --check` as `sem-matrix`, and fails when `lean/verification.json` or the
  tables of `lean/README.md` differ from what the built library says. Still to
  do: it also fails when the whole-library sweep (`library.axioms`) is more
  than the three axioms or has `sorryAx`.
- A pull request that touches a trusted file runs `make mutants-spec` (shard
  it as `mutants.yml` does). The goal is 95 of 95 caught, and the run time is
  recorded in the job.
- `AGENTS.md` says what gates a push and what does not.

**P0.2 Verdicts of the named specification (E).** Issue
[#2192](https://github.com/soasme/manyan/issues/2192).
- `model_invariant_holds`, `model_deadlock_free` and the violated forms, and
  their `written_*` twins, are restated over behaviors `b` with `tsem` of the
  SPECIFICATION and the constraints, with no `modelInit` or `modelStep`
  premise. `statementModules` of each then contains
  `Manyanlib.Ref.Spec.Temporal`.
- The lemma they share is proved: a behavior of `tsem ... (.name s)` that
  meets the constraints satisfies `modelInit` and `modelStep`, from
  `tlcParts_conv` (`Ref/Graph.lean:1045`).
- A definition of the formula `Init /\ [][Next]_<<vars>>` for `INIT` and
  `NEXT` configurations, and the same statements against it.
- The 74 proved lines of SPECIFICATION configurations keep their `proved`
  label.

**P0.3 Total functions in statements (E).** Issue
[#2197](https://github.com/soasme/manyan/issues/2197).
- `Expr.names`, `Expr.binds`, `Expr.rebinds`, `levelOf`, `setsBuilt` and
  `Spec.Model.subs` are structural or well-founded definitions, as `den` is
  (`termination_by structural`). `Expr.predOnly` (`Ref/Sem.lean:473`) is too,
  or the evaluator no longer reaches it in a premise.
- `partialFunctions` in `verification.json` is empty for every theorem of the
  verdict groups.
- One kernel-checked instance: the module `DieHard` of `tests/ref`, with
  `mkWorld`, `mkModel` and `md.check` decided by `decide +kernel`, and the
  theorem `model_invariant_holds` applied to it, as a `ManyanlibTest` example.
  Its time and memory are in the PR. It is the first witness that the premises
  of a verdict theorem are satisfiable in Lean.

**P0.4 "As written" independent of the flattener (E).** Issue
[#2198](https://github.com/soasme/manyan/issues/2198). Depends on P0.3.
- The substitution of an `INSTANCE ... WITH` is read from the syntax tree of
  the declaration, as Specifying Systems section 17 reads it. `substLets` is
  proved equal to it.
- The statement of `writtenSem` reaches only trusted modules. `hfl :
  flattenParts ... = .ok fm` leaves the premises of the `written_*` theorems.

**P0.5 Fidelity of the port, and witnesses (E).** Issue
[#2199](https://github.com/soasme/manyan/issues/2199). Depends on P0.3 for the
witnesses.
- A script reads the nine theories of tlapm at a pinned commit and lists their
  `axiomatization` and `definition` names. A table in the tree maps each to a
  declaration of `Spec/Logic.lean`. The script fails on a name in the table
  that the theory no longer has, and on a declaration of `Logic.lean` that
  cites a theory and is not in the table. The three deliberate differences
  above are in the table as such.
- `preludeSrc` is compared with the jar's standard modules by
  `tests/ref_modules.py`, and `^` with the book's `ProtoReals`.
- Each of the 49 rows has a golden in `tests/ref` with a `proved` line, named
  in the matrix. Today rows 4, 6 and 34 have lines for only some of their
  forms.
- The existence of models covers every structure constraint the theorems use
  (`Spec.consistent` exists; add the `CardAxM` constraint used for Sets.tla's
  `Cardinality`).

**P0.6 Coverage ledger (E).** Issues
[#2193](https://github.com/soasme/manyan/issues/2193),
[#2194](https://github.com/soasme/manyan/issues/2194),
[#2195](https://github.com/soasme/manyan/issues/2195).
- The 49-row table is in the tree: row number, name, theorem names, the probe
  inputs (from `origin/probe/sem-recount-5`) and the expected class of answer.
- `verification.json` records the counts of `proofs.out` by label
  (`proofsOut`): `proved as written`, `proved` of a transformed module, `not
  proved`, `undefined`, `unknown` and `error`, and of the proved lines the
  properties against `tden` (`(tsem)`) and those against `toLtl`. A drop in
  `proved as written` or in the `(tsem)` lines fails the job.
- The 21 non-`tsem` property lines are either moved into `(tsem)` or labelled
  apart, and no sentence gives one percentage across labels.

**P0.7 A smaller trusted base (E, and R for the second item).** Depends on
P0.4, P0.5.
- Every trusted file names, for each definition, its source: a theory and a
  name, or a section of Specifying Systems.
- `Ref/Temporal.lean` (318 lines of lemmas) leaves the trusted list, or the
  lemma it exists for, `mkModel_fairness`, moves into a file that is checked
  and not trusted. `Ref/Syntax.lean` (614 lines) is split so that the trusted
  part is the declarations of `Expr`, `Module` and `Config`.
- R: a proof that the prelude's definitions of `Head`, `Tail`, `Cardinality`
  and the others are what the standard modules define needs a mechanical
  reading of TLA⁺ text. Until there is one, the text comparison of P0.5 is the
  check.
- The 19 theorems of [#2200](https://github.com/soasme/manyan/issues/2200) are
  re-stated against `Spec.Model.den` or removed, and `Ref/Fragment.lean`'s
  `den` is in no statement.
- The total of the trusted list does not grow. Today it is 2,554 lines.

#### P1. Stronger semantic guarantees

Goal: the evaluator's three answers each have an exact theorem, and the
fragments are named with their limits.

**S1 Exact answers (E, with R).** Depends on P0.2.
- A theorem of `eval` with three clauses: `value v` means `v` in every model;
  `undefined` means two models differ; `unknown` carries a reason.
- E: `Outcome` gets three reasons for `unknown`, apart: TLA⁺ leaves it open,
  the evaluator has a limit (fuel, fragment, budget), or the run raised an
  error as TLC does. `manyan-sem` prints the class.
- E: each of the 17 `undefined` answers of `tests/ref/exprs.out` has a
  two-model theorem in the style of `Spec.apply_open` (2 have it), or is
  reclassified as an evaluator limit.
- R: a general criterion for "two models differ" for an expression of the
  fragment. The fragment for which a criterion is proved is stated, and no
  claim is made for the rest.

**S2 Completeness and termination for defined fragments (E).** Depends on S1.
- A fragment F0 of closed expressions over finite enumerated sets, bounded
  quantifiers, integers and the constructs of rows 1 to 28 that need no `Nat`
  enumeration.
- Theorems: for `e` in F0 whose value every model agrees on, `eval e` answers
  that value, at a fuel given as a function of the size of `e`. `eval e` is
  never `unknown` for `e` in F0.
- The acceptance check is the lines of `exprs` that are in F0: all answer a
  value, and the fuel bound is a theorem and not a constant.
- No completeness is claimed outside F0. TLA⁺ equality of arbitrary sets is
  undecidable.

**S3 Compositional correctness (E).**
- `Core` is closed under substitution of a fragment expression for a name
  (`core_subst`), and the soundness of an expression follows from that of its
  parts in one theorem that is not a case per construct.
- Every pair of the 49 constructs is nested in a `proved` golden or listed in
  `verification.json` as open with its reason.

**S4 Coverage gaps (E).** Depends on P0.6.
- Rows 15, 23, 33, 34 and 49 have no `not proved` line whose model answer is
  definite. Today `BookInstance` has 10 (`tests/ref/proofs.out`).
  [#2156](https://github.com/soasme/manyan/issues/2156) closes some of them.
- Rows 41 and 42 re-enter the table with a verdict theorem for `\EE` with a
  finite hidden domain (`law_tEE_hidden` exists).
- INSTANCE substitution, recursive definitions (`RecLocal`, `RecLocalInst`),
  LET shadowing ([#2169](https://github.com/soasme/manyan/issues/2169) on
  [#2156](https://github.com/soasme/manyan/issues/2156)), `\cdot` beside
  recursive operators, fairness of an instance (`InstFair*` in `tests/prove`)
  each have a row in the matrix with a golden.
- Issues [#184](https://github.com/soasme/manyan/issues/184),
  [#185](https://github.com/soasme/manyan/issues/185).

**S5 Finite-domain enumeration (E).**
- For each `SetE` the list `eval` enumerates has, in every model, exactly the
  members of the set (`ev_set_sound` for the fragment; the rest of the
  enumerators get theorems).
- Where a budget cuts enumeration, the answer is `unknown` by a theorem, not
  by the code.
- Done when each enumerator of a `SetE` has a theorem listed in the matrix row
  of its construct.

**S6 Parser and the link to the source text (E, with R).** Depends on P0.7.
- E: `Ref/Parse.lean` has no `partial` function on the path of `parseModules`
  (26 today). Each is a structural or well-founded function, or a fuel-bounded
  one with a theorem that the fuel is enough.
- E: a relation `Parses : String → Module → Prop` written as an inductive
  definition of TLA⁺'s concrete syntax (the operator table, the layout rule
  for `/\` and `\/` columns, `LET`, `CASE`), and `parse_sound : parse s = .ok
  m → Parses s m`.
- R: the layout rules of junction lists and the context-dependent operator
  table are not specified in a form a relation can hold. SANY's parser is the
  reference, and each rule needs a reading and a test set.
- The round trip of `make sem-print` (14,219 definitions of the specs in
  `tests/`) and the comparison of `make sem-sany` keep passing.

**S7 Machine-checked apart from empirical (E).**
- Every public statement about `manyan-sem`'s coverage cites
  `verification.json` levels. A sentence that says "tested against TLC" says
  `D` and not `P`.
- The matrix has no row whose `P` level rests on a suite.

#### P1. Verified model checking

Goal: the search in Lean has one theorem whose premises say exactly when a
pass means the property holds.

**M1 Enumeration of initial states and successors (E).**
- `Gen` is sound and complete against `den` for the fragment, in every model,
  under the budget. `genStates_M` and `states_M` exist for the fragment; the
  theorem is stated for the whole `Model`, including the constraints. Done
  when `verification.json` lists it with a statement that reaches
  `Spec.Model.den`, the `C` level of the enumeration row is `yes`, and the
  budget and fragment are in its assumptions.

**M2 Reachability and invariants (E).** Depends on P0.2.
- A pass on an invariant means every behavior of the SPECIFICATION keeps it,
  in the statement's own terms. The violated direction gives a finite prefix
  of a behavior of the SPECIFICATION. Done when the 241 invariant lines of
  `proved as written` in `proofs.out` use the P0.2 theorems and the `P` level
  of the invariant row is `yes`.

**M3 Deadlock (E).**
- A definition of deadlock in `Spec` (a reachable state with no successor that
  is not a stuttering step), as TLC defines it, and both directions stated
  against it. Done when the 130 proved deadlock lines of `proofs.out` use
  them.

**M4 Temporal properties, fairness and lasso counterexamples (E).**
- `tableau_none` and `satisfiable_none` (`Ref/Tableau.lean`) give a soundness
  theorem for a pass. The statement is stated of `tden` for every property the
  check accepts, not only those of `tsemOk?`
  ([#2193](https://github.com/soasme/manyan/issues/2193)).
- A lasso counterexample satisfies the specification's fairness as `tden`
  reads it, and not the property. `validate_sound` is the Ref-level form.
- Done when `proofsOut` in `verification.json` counts 0 property lines against
  `toLtl`, or those lines carry their own label and no claim of verification.
- The liveness verdict may be cross-checked by Lasso's verified checker
  ([#278](https://github.com/soasme/manyan/issues/278)). Lasso is not a
  dependency today. The bridge has to encode stuttering and `ENABLED`, and the
  toolchains differ (4.36 and 4.34).

**M5 Counterexamples valid against the semantics (E).**
- A reported counterexample is a behavior of the SPECIFICATION by `tsem`, for
  invariant, deadlock and property violations. The trace text the user sees is
  `Val.show` of its states. Done when `Model.validate_sound` and the trace
  theorems are restated against `tsem`, and `tests/ref_spec.py` still passes.

**M6 Exact conditions under which a pass implies the property (E).** Depends
on P0.2, P0.3, M1, M4.
- One theorem `check_sound`: if `check` reports the result `pass`, then for
  every model `M` with `Axioms` and `Fresh`, every behavior with `tsem` of the
  SPECIFICATION and the constraints satisfies every property and invariant.
  Its premises are the list of what the result depends on: the fragment, no
  universe, no `SYMMETRY`, no `VIEW`, the budget not hit, the constants as the
  configuration gives them. `manyan-sem model` prints `verified` only when
  they hold.
- The same for `fail`: the trace is a behavior that violates it.

**M7 Termination under a finite-state assumption (E).** Depends on S2.
- If the set of reachable states is finite and each enumeration terminates,
  then `explore` terminates within the number of reachable states plus one
  levels, and the result is `pass` or `fail`, not `unknown`. The theorem names
  the assumptions.
- Assumptions about finiteness of the model are premises of the theorem, not
  checked at run time.

**M8 Reductions (R).** Depends on M6.
- Symmetry: a group action on states that preserves `Init` and `Next` and the
  property, and a theorem that the quotient search has the same verdict. A
  proof for safety is engineering. For liveness with `VIEW`, TLC itself is in
  question ([#167](https://github.com/soasme/manyan/issues/167)), so the
  statement has to be chosen first.
- `CONSTRAINT` is in `modelInit` and `modelStep` today. `SYMMETRY` and `VIEW`
  are dropped by the reader
  ([#2202](https://github.com/soasme/manyan/issues/2202)), so until this item
  lands the tool says so when they are in the configuration.

**M9 End to end (E).** Depends on M6, S6.
- `manyan-sem`'s `Main.lean` calls only functions that have theorems, through
  one function `run : Args → IO`, and the text it prints of a verdict is
  `render v` with `parseVerdict (render v) = v`.
- The printed trace is `Val.show`, and a theorem says `Val.show` is injective
  on the values the search produces.
- The matrix shows `E` as `yes` for rows whose whole path from `Parses` to
  `render` has a theorem.

#### P2. Carrying the guarantees to Manyan

Goal: the C engine and `-jit` search, and a verified checker in Lean validates
what they find. The engines stay outside the trusted base.

**C1 Certificates (E).** Depends on M6, M9. Issue
[#164](https://github.com/soasme/manyan/issues/164).
- Pass certificate: the set of reachable states and what shows it contains
  `Init`, is closed under `Next` and implies the property. Fail certificate: a
  trace.
- A Lean checker `certify` with the theorem that an accepted certificate
  implies the property of `tsem` of the SPECIFICATION, for an invariant first,
  then a property with fairness (a ranking argument or a lasso with a fairness
  witness).
- Hashes of states are not certificate content: a certificate holds the
  states, so a fingerprint collision cannot make a checker accept a false
  pass.

**C2 Engines emit evidence (E).** Depends on C1.
- The C engine and `-jit` write certificates for a pass and for a fail.
  `manyan -certify` runs the Lean checker on them, and a run that the checker
  rejects exits with an error.
- Done when: on the specs of `tests/spec` that both the engine and
  `manyan-sem` handle, each verdict has an accepted certificate.

**C3 Translation validation (E, R for machine code).** Depends on C2.
- Manyan's IR and each optimization pass: a semantics for the IR in Lean, and
  a per-run check that the optimized IR simulates the reference. The check is
  in the verified checker, not in the engine.
- R: `-jit` emits machine code. Validating it against the IR needs a machine
  model, and no claim is made until there is one. The certificate route above
  avoids it, because it checks the result and not the code.

**C4 The remaining trust boundary (E).**
- A diagram and a list of what production still trusts: the Lean checker's
  compiled binary, its reader of certificates (verified as part of the checker
  or listed), the kernel and the compiler. The engine's code is not in it.

**C5 Size, generation and checking cost (E).**
- For each model of `bench/` and the corpus of `full-bench`: certificate size,
  generation time over engine time, checking time over engine time, and
  memory, in a table produced by a script.
- Target for the first release of C2: checking at most 20 times the engine's
  time on at least 80% of the models that the engine finishes in a minute. The
  target is written down and the table reports what is met.
- R: certificates of reachable sets grow with the state space. An inductive
  invariant as the certificate is much smaller, and finding one is the
  research question ([#163](https://github.com/soasme/manyan/issues/163)).

**C6 Scalability (R).**
- A certificate of 10⁹ states does not fit in memory. Symbolic and inductive
  certificates, and checking in a streaming order, are the open problems. No
  claim of verified results for large models is made until C5's table says it.

### Before saying it

Each statement has its own conditions. None of them follows from a green
build, from the axiom audit or from 49 of 49 coverage.

#### 1. "TLA⁺'s semantics is machine-checked"

- The trusted files are listed, pinned and checked by CI (P0.1), and the list
  does not contain code that is under test (P0.4, P0.7).
- The ported logic is compared with the Isabelle theories by a script, and the
  differences are listed (P0.5).
- `make mutants-spec` runs in CI and catches all 95 mutants (P0.1).
- The claim names what it covers: TLAPS's object logic for constant
  expressions, the laws of Specifying Systems in `Spec/Laws.lean`, `tden` for
  temporal formulas, `modSem` for modules. It says the syntax tree is the
  input, and that the parser is tested, not proved, until S6.
- Today: the models exist, the laws are proved, and `make test-sem` pins the
  trusted files and the headline statements. The script that compares the port
  and the run of `make mutants-spec` in CI are missing.

#### 2. "A verified TLA⁺ reference evaluator"

- Everything in 1.
- The answer triple of S1 is a theorem, with the reasons for `unknown`.
- Completeness and termination hold for a named fragment (S2), and the claim
  says outside it the answer may be `unknown`.
- The premises of the soundness theorems are kernel-checkable (P0.3) and one
  instance is checked.
- The link from source text to the tree is a theorem (S6), or the claim is
  restricted to "for an expression given as a syntax tree".
- Printing is a theorem (M9), or the claim says the printed text is tested.

#### 3. "A formally verified TLA⁺ model checker"

- Everything in 2.
- `check_sound` (M6) is a theorem over the SPECIFICATION's behaviors, with
  premises the tool prints.
- Enumeration, reachability, deadlock and temporal verdicts are sound and,
  under finite-state assumptions, complete and terminating (M1 to M4, M7).
- A counterexample is a behavior of the SPECIFICATION by `tsem` (M5).
- The claim does not cover `SYMMETRY`, `VIEW` or a universe until M8, and says
  which premises the run met.
- The claim does not say "complete" of the checker where the problem is
  undecidable.

#### 4. "A production model checker with independently verified results"

- Everything in 3 for the Lean checker.
- Every verdict of the production engine that is called verified has a
  certificate accepted by that checker (C1, C2), and a verdict without one
  says it is not verified.
- The trust boundary of C4 is published, and the engine is not in it.
- Certificate size and checking cost are published (C5). The claim states the
  largest model class for which they are met.

## 6. Production traces

Trace validation checks that a real system's log is a behavior of its spec.
The reference case is [etcd/raft](https://github.com/etcd-io/raft/blob/main/tla/README.md), and the goal is to
do for any system what it does for Raft.

What etcd/raft does:

- Its code emits 19 kinds of trace event, such as `BecomeLeader` and
  `SendAppendEntriesRequest`, where the state changes. A `TraceLogger`
  interface takes them, and only a build with the `with_tla` tag has them: other
  builds get a no-op ([state_trace.go](https://github.com/etcd-io/raft/blob/main/state_trace.go)). Each event is
  an ndJSON line with the node, its term, vote, commit index, role, log
  length and configuration, and the message or configuration change.
- A trace spec, [Traceetcdraft.tla](https://github.com/etcd-io/raft/blob/main/tla/Traceetcdraft.tla), extends the
  model and reads the log with `ndJsonDeserialize`. Each event lets one action
  take a step. The log gives some of the variables, and the model chooses
  the rest. A property says that some behavior matched the whole log.
- The nodes run on one machine and write one file, so that the order is
  causal. [validate.sh](https://github.com/etcd-io/raft/blob/main/tla/validate.sh) sorts the lines by time and
  checks several files in parallel, or the first `MAX_TRACE` events of each.
- None of its GitHub workflows runs this; `validate.sh` is run by hand. Its
  known issues are a partly persisted log, which needs a nondeterministic
  step, and long traces: a few minutes for 3,000 events, and more than
  linear growth after that.

What Manyan does: `manyan -validateTrace FILE` checks a recorded ndJSON or ITF
trace offline, each state naming some of the variables or none, and exits 12
when no behavior of the spec matches. `manyan-sem validate` cross-checks it, and
model-based testing drives an implementation from a spec with `mbt.replay` and
`mbt.walk` ([manual](manual.md#trace-validation)). Event traces take a trace
spec written in TLA⁺, as TLC's do. etcd/raft's own `Traceetcdraft.tla` and
`example.ndjson` run unchanged, with `-allow-io` and `-DTLA-Library` naming
the CommunityModules jar. On 0.33.2 the run needed 13 GB at 3,000 events
([#167](https://github.com/soasme/manyan/issues/167)). In 0.35.0 the whole log, 4,888 events, passes in
8 m 43 s with 1.4 GB, where TLC 1.8.0 takes 40 m 32 s with 4.4 GB (one run
each on a GitHub Linux runner).

What is missing:

- **Read etcd's event format, or a mapping from it.** A trace of events needs
  a trace spec like etcd's, written by hand. Take a table of event names to the
  actions and variables they show, so that the common case needs no TLA⁺.
  Start by running etcd/raft's spec and log as a test, with their Apache-2.0
  licence.
- **Long traces.** Validating thousands of events should take seconds and
  memory in proportion to the trace. From 3,000 events to the whole log
  above, Manyan takes 10 times as long for 1.6 times the events
  ([#169](https://github.com/soasme/manyan/issues/169)).
- **Traces from many nodes.** etcd needs every node on one machine, in one
  file. Read one file per node and merge them in order, by a timestamp or a
  logical clock the events carry, and say when two events cannot be ordered.
- **In CI.** Check many trace files in one command, in parallel, with one pass
  or fail line each, as `validate.sh` does, and a recipe for a CI job that
  fails the build on exit 12.
- **Explain a failed trace.** Today the report says only "No behavior of the
  specification has the trace's first N states." and prints one behavior
  that has the first N-1. For each matched step it should name the action
  that took it and the values the trace did not mention. At the failing
  step it should list the states the spec could have reached, and for each
  enabled action the variable where its result differs from the trace's
  next state. It should hint at the usual causes, a state repeated where
  `Next` allows no stutter or a variable that is not the spec's, and print
  the report as JSON beside the text. What is accepted does not change
  ([#166](https://github.com/soasme/manyan/issues/166)).
- **An online mode.** Check events from a running system as they arrive, and
  flag a violation at once, instead of after the log is written.
- **Adapters.** Small libraries that emit the trace format from real code, so
  that users do not write it by hand. They emit only in a build that asks for
  them, as etcd's tag does, so a production build pays nothing.
- **A partly persisted write.** A log record that stands for a write that may
  have reached the disk in part, as a crash leaves it. etcd lists it as a
  known issue.

### A shared trace standard

The convention today is ndJSON events read through CommunityModules' `Json`
module. It comes from the TLA⁺ trace validation work of Cirstea, Kuppe,
Loillier and Merz, "Validating Traces of Distributed Programs Against TLA⁺
Specifications" (SEFM 2024, [arXiv:2404.16075](https://arxiv.org/abs/2404.16075)),
and etcd/raft uses it. Each project still picks its own field names and
writes its own trace spec. The aim is a standard that other tools can adopt:
Manyan is one client of it, not its owner, and it is to be offered to the
TLA⁺ community, as the `tlasm` files are (goal 7).

- **An ndJSON event schema.** A documented, versioned schema for trace
  events. Every event has a node, a clock or a sequence number, an event
  name, the variables it logs and which it leaves out. The schema says how
  events from many nodes are merged and ordered, and how a project adds its
  own fields. It stays compatible with the files etcd/raft writes, and CCF's
  are checked before version 0.1 is final ([#181](https://github.com/soasme/manyan/issues/181)).
- **An OpenTelemetry adapter.** Turn the spans or log records that a system
  already emits through OpenTelemetry into schema events, so that
  instrumented code gets trace validation without new logging ([#182](https://github.com/soasme/manyan/issues/182)).
- **A TLA⁺ helper module.** A module that trace specs share: reading schema
  traces, matching events to actions, partial states, and the common
  `TraceView` and `TraceMatched` patterns, so that each project stops
  rewriting them. It works under TLC as well as Manyan, and could later go
  to CommunityModules ([#183](https://github.com/soasme/manyan/issues/183)).

## 7. Ecosystem

Manyan ships with a package manager for TLA⁺ specs that belongs to no one
tool. Two files describe a project's dependencies: `tlasm.json`, the
manifest, and `tlasm.lock`, the lock file ("tlasm" stands for TLA⁺ spec
manager).

- A written standard for both files, so that TLC, Apalache, TLAPS and other
  TLA⁺ tools can read them too. Manyan is one client of the standard, not its
  owner. The standard is to be offered to the TLA⁺ community.
- At first, dependencies resolve into a local directory that existing tools
  already read, such as a library path for TLC's `-DTLA-Library` or SANY's
  search path.
- Commands: `manyan -add`, `manyan -remove`, `manyan -sync`, and the others a
  package manager needs.
- Dependencies come through git, from git URLs (`git@` and `https`) and
  release tags.
- Workspaces, as in npm and Cargo: several packages in one repository share one
  lock and depend on each other by path ([#251](https://github.com/soasme/manyan/issues/251)).

In 0.37.0, tlasm's theme is what a TLA⁺ project needs from its manifest, as
projects in other languages have it, workspaces among them
([milestone](https://github.com/soasme/manyan/milestone/4)).

A spec that EXTENDS or INSTANCEs tlasm packages cannot be sent as a `.tla`
file and a `.cfg` file alone. Whoever receives it, whether a model checker,
a CI job or a person, must first resolve the dependencies, and may resolve
different versions than the sender did. `tlasm.lock` pins them, but it is
a recipe: using it takes the network, a client and the git hosts being up.
A bundle is the finished thing, as the output of `npm pack` or a JavaScript
bundler is for the JavaScript ecosystem.

- One file holds the root module, its configuration, and every module it
  needs, each dependency's at the exact version `tlasm.lock` pins, with the
  hash of each file. Checking a bundle needs no network and no tlasm.
- `manyan -bundle` makes one from a project, and a check takes a bundle
  where it takes a module today. A bundle made from a lock that is out of
  date is refused, as `-sync -locked` does.
- To decide in the work:
  - the format: an archive of the files as they are, or one flattened
    `.tla` with the modules renamed. Renaming changes what a spec says, and
    one archive keeps each file's own hash. A flat file is the one a checker
    that knows nothing of bundles could read;
  - whether standard modules go in the bundle or are named in it. Bundled
    modules make a check independent of the checker's own; named ones keep a
    bundle small and let TLC's, Apalache's and Manyan's differ as they do;
  - how a bundle names its root module and its configuration, and which
    configuration when a package lists several `models`;
  - how a bundle links to its lock, so it can be rebuilt, and how the lock's
    hashes and the bundle's agree.
- A bundle that TLC and Apalache can read too would pass specs between
  checkers, such as the arena and tlaplus-mc-standalone, which run one spec
  on several checkers. It goes into the standard, with `tlasm.json` and
  `tlasm.lock`, so it is not Manyan's alone.

Done when a bundle made on one machine checks on another with no network
and no tlasm, with the same state counts, and a change to any dependency's
file changes the bundle's hash.

A model-checker manager installs and manages versions of TLA⁺ model
checkers, much as rustup does for Rust. Today a user installs each checker,
TLC, Apalache and the rest, by hand. With the manager, a project integrates
only Manyan, which gets the other checkers when they are needed. It
simplifies model-checker onboarding for tools such as Specular.

- Install, list and switch versions of each checker, with one pinned version
  per project. The pins can live beside `tlasm.json`, as a setting of their
  own that does not merge with the spec dependencies.
- A separate project that builds each checker at its different versions and
  ships them as ready-to-run release artifacts, as python-build-standalone
  does for the Python builds that uv installs. Users then do not build or
  install each checker themselves.
- Manyan is the front door. A user runs a check through `manyan` with a
  chosen backend, for example a backend flag, and Manyan sets up that checker
  on demand and runs it as a proxy.
- No registry or hosting beyond the release artifacts.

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
   ("Checked, not proved"), each gap an issue in the
   [0.36.0](https://github.com/soasme/manyan/milestone/2) and
   [0.37.0](https://github.com/soasme/manyan/milestone/4) milestones.
   In order of risk to a verdict:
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

6. **A type annotation standard.** Version 0.1
   ([types.md](standards/types.md)) says what Apalache's `@type:` and
   `@typeAlias:` comments may say, where they go, the type of each
   operator and which modules are well typed: Apalache 0.63.0's Type
   System 1.2, with where Manyan differs. Each rule has a test that names
   it, run on Apalache too, and `make fuzz-types` compares the two on
   random modules. What remains:
   - **Meaning.** Each type is a set of TLA⁺ values, to be defined in
     `Manyanlib.Types`, so `x : T` means `x \in T`, and a spec's `TypeOK`
     follows from its annotations. That a well-typed operator, given
     values of its argument types, gives a value of its result type
     wherever it is defined is to be a theorem in Lean, not a property of
     the checker, with `manyan-sem` for what a type means.
   - **Gaps.** Instances with parameters, and community modules without a
     file beside the spec, which Apalache types.
   - **Uses.** `-symbolic`'s encoding, a fixed layout for a GPU kernel
     (Considering), tanny's models of Rust and TypeScript types, and
     proofs that start from the types instead of an invariant.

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

## Not planned

- **Monotonic data types.** A speed and library idea, not a gap in TLA⁺'s
  semantics: a `VIEW` already normalises counters, as the TLC maintainers
  answered in tlaplus/tlaplus#854 ([#158](https://github.com/soasme/manyan/issues/158), closed).
- **Automatic parameterized cutoffs.** A cutoff is valid only with a theorem
  about the protocol's shape, and a wrong cutoff gives a false pass. A sweep
  over N is one command and needs no feature, and a proof for all N belongs to
  goal 5.
- **A P frontend.** P has its own semantics and its own checker. The
  translation is large, and the gain is a second way to run P models.
- **PlusCal frontends.** Manyan checks a module's PlusCal translation as SANY
  does, so PlusCal already works through text. Showing traces in PlusCal
  terms is a feature of the editor, not the checker.

## What stays

- The core language in one C file and one header, and the operators TLC
  computes in Java in another pair, on the core's API; no dependencies.
- A verdict is TLA⁺'s, as `manyan-sem` decides it; TLC and Apalache are checked
  against it too, and where they differ the manual says so.
- How a result is printed is the output specification's (TLC's until it
  exists). It changes deliberately, by a new version, never by accident.
- With any number of workers, the output is identical to a one-worker run.
