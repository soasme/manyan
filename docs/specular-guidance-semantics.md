# Specular modeling guidance for Manyan: the TLA+ semantics

This REPLACES `docs/specular-guidance.md` and the "Specular analysis" section of
`AGENTS.md`, which scope a different run (the distributed search). Where they
disagree with this file, this file wins.

## Required

### Goal

Find bugs in how Manyan's C code implements what a specification MEANS: a wrong
verdict, value, state count or trace; a valid module rejected or an invalid one
accepted; a crash, memory error or hang.

### Scope

In scope (`manyan.c`, `manyan-std.c`):

- the parser and SANY-style semantic analysis: levels, scoping, INSTANCE and
  substitution, LOCAL, RECURSIVE, LET
- the evaluator: sets, functions, records, sequences, strings, integers and
  overflow (and `-strict`'s integers up to 480 bits), CHOOSE, lazy values and
  their normalization, fingerprints and equality of values of mixed kinds
- evaluation caches (memo of calls, cached levels, constants evaluated once)
  and the compiled code of `-jit` against the interpreter
- the standard and community modules: TLC, TLCExt, Sequences, FiniteSets,
  Bags, Json, IOUtils, Randomization, and `-DTLA-Library` (directories, jars)
- the configuration: CONSTANTS, overrides, model values, SYMMETRY, VIEW,
  CONSTRAINT, ACTION_CONSTRAINT, ALIAS, POSTCONDITION
- liveness and fairness checking, and `-strict` against the default answers

Out of scope: workers, `-coordinator`, `-join`, `-metadir`, checkpoints,
`-recover`, signals (an earlier run covered them), `-symbolic`, `-typecheck`,
`-fmt`, `-lint`, the bindings, `lean/` itself (report a wrong manyan-sem answer
as a side note only).

### Oracles: what is already covered, and must not be reported

Prepare them before the run, and do not build them inside it (no `lake` on a 4 GB machine):

- TLC 1.8.0 at commit 7c00e6c with CommunityModules, the oracle of every
  default answer: `java -cp .obj/tla/<TLA_REV>/tla2tools.jar:.obj/CommunityModules-*/modules.jar tlc2.TLC -workers 1 M.tla`
  (`make tla-tools`) (run it in the model's own directory).
- `manyan-sem` 0.32.3, the Lean reference semantics, the oracle of `-strict`:
  the `manyan-sem` of the release's `manyan-sem-VERSION-linux-x86_64.tar.gz` (see
  `lean/README.md`; `unknown`/`undefined` decide nothing).
- Manyan 0.32.3 as released:
  the release's `manyan` (`manyan-VERSION-linux-x86_64.tar.gz`).
  To instrument or sanitize, build in your own copy:
  `make manyan PGO_TOOLS=`.

Already covered or known. Do not report:

- anything `tests/spec` pins (about 3700 files: TLC's own models, the
  ValidationTestSuite, a test per earlier fix) or `tests/lint` pins (SANY's
  corpora; not present in this copy);
- what the fuzzers already compare: `make fuzz-oracle` (random constant
  expressions), `fuzz-grid` (each standard operator on each kind of value),
  `fuzz-sem`, `fuzz-model`, `fuzz-live`, `fuzz-check`, `fuzz-sim`,
  `fuzz-modules`, `fuzz-config`, `fuzz-notation`, `fuzz-layout`,
  `fuzz-traces` (`tests/fuzz.py`). Read what each GENERATES, then aim at what
  its generator cannot produce. A simple operator on a simple value is covered.
- everything in `docs/manual.md`, "Limitations" (decisions and known gaps) and
  "TLA⁺ or TLC: -strict";
- anything fixed in `CHANGELOG.md` or filed in GitHub issues (read them with
  `gh issue list -R soasme/manyan --state all`; READ only). Open: #140
  (manyan-jit.c missing), #136 (memory budget).

A difference from TLC is a bug only if it is not one of the above. Where TLC
fails with a Java exception or hangs, Manyan answering otherwise is intended.

### Where to look (what the oracles reach least)

1. Code added since 0.31.0 (`git log v0.31.0..HEAD -- manyan.c manyan-std.c`):
   the whole `-strict` mode, `-strict`'s big integers (every consumer of an
   integer: intervals, Cardinality, `..`, sequence indices, `\div`, `%`, `^`,
   TLC module operators, Json, ALIAS, VIEW, fingerprints, SYMMETRY, traces),
   jar reading of `-DTLA-Library`, a specification followed through operator
   applications and LET (0.32.3), fairness applied to safety properties under
   `-strict`, LOCAL with RECURSIVE.
2. Interactions of two or three features a random generator does not compose:
   parameterized INSTANCE `I(p)!Op` with WITH substitution of operators,
   nested INSTANCE chains, LOCAL INSTANCE, LAMBDA and higher-order parameters
   through instances, RECURSIVE inside LET inside an instance, ENABLED and
   `\cdot` through substitutions, label and subexpression names (`Op!1!2`),
   config overrides `X <- Y` and `[M]` overrides of instanced operators.
3. Levels and caching: is any result cached as constant (or per state) when it
   reads a variable, a primed variable, a TLCGet/TLCSet register, an operator
   argument, `@`, a substitution or a dynamic bound?
4. SYMMETRY, VIEW, CONSTRAINT, ACTION_CONSTRAINT, ALIAS, POSTCONDITION combined
   with each other, with liveness, and with functions, LAMBDAs, lazy sets and
   records holding model values; typed model values (`a_x`).
5. Equality and fingerprints of equal values built differently (lazy sets,
   `SUBSET`, `[S -> T]`, `Seq`, `UNION`, tuple/function/record, empty values)
   as states, under SYMMETRY, in CHOOSE order and in printed order.
6. `-jit` against the interpreter on the same spec (values, errors, counts).
7. Json, IOUtils, Randomization, TLCExt: argument shapes, escapes, unicode,
   large and negative numbers, errors, files.
8. Robustness of the parser and config reader on unusual but legal syntax, and
   deep or malformed input (crash, not just a diagnostic).

## Optional

### Modeling advice

Most of this code is a sequential evaluator, where a TLA+ model adds little.
Model only where there is real state and an ordering that matters: evaluation
caches and their invalidation, lazy value normalization in place (a value
compared, then fingerprinted, then printed), arena reset and values that
outlive it, the liveness tableau and SCC search with SYMMETRY/VIEW. Everywhere
else, differential testing of candidates against the oracles is the evidence.

Keep the candidate list to the ~35 most promising, each with a concrete
two-to-twenty-line spec that would show it. Run that spec against Manyan and
the oracle during analysis when it is cheap, and drop candidates that agree.

### Confirmation

A finding is a lead until a repro shows it against Manyan's code. A repro is
`NAME.tla` + `NAME.cfg`, the Manyan command, the oracle command, and both
outputs with exit statuses, saved in the run's `repro/` directory. State
whether it reproduces on the released 0.32.3 binary. Say which suite would hold
it (usually `tests/spec`).

Severity: Critical, a verdict, count, value or trace silently wrong; High, a
crash, memory error, hang, or a valid spec rejected / an invalid one accepted
in a way that changes what is checked; Low, a message, error text or document.
A difference from TLC that is a choice gets no severity.

### Rules of the machine

- Never file, comment on or edit GitHub issues or PRs, and never `git push`.
- 4 GB of RAM, shared with other people's jobs; do not kill processes you did
  not start. Run Manyan and TLC under `timeout 60` and `ulimit -v 2000000`
  (not for Java: `tlc-oracle` caps its own heap). One Java at a time per agent.
- Keep scratch files in the run's directory, never `/tmp`, and delete large
  outputs. Disk is short (about 15 GB free): no extra copies of the repository.
