# AGENTS.md

## Code taste

Before you finish, ask:

- What can I delete until nothing cannot be deleted?
- Would a newcomer read this without help?
- Did I solve the real problem?
- Did I followed YAGNI (You ain't gonna need it)?
- Does it match its neighbours?

Trust your discomfort. If something feels ugly, find out why and fix it. Check what means not ugly:

* **Is simple.** Remove parts until nothing more can go. As few concepts and branches as possible.
* **Solves the right problem.** Check the problem first. A neat answer to the wrong question is waste.
* **Looks easy.** Hard work hides behind a clear result. Keep refining until it 
* **Is timeless.** Prefer designs that will still make sense in ten years over fashion.
* **Uses symmetry.** Make similar things look and behave alike. Break the pattern only for a reason.
* **Fits its parts to the whole.** Follow how the system already works. Do not fight it.
* **Is suggestive.** A good core makes the next feature obvious. Prefer general tools over special cases.
* **Is strong, not fussy.** Skip needless ornament, config, comment and abstration.
* **Is redesigned.** Expect the first draft/implementation to be wrong. Rewrite it when you see better.
* **Can borrow.** Copy good designs, then adopt. Imitation teaches taste.
* **May be odd.** A bold or unusual choice is fine when it is simpler or truer.
* **Keep stable, strong, and speedy.** API stability, rock solid testing and verification, and high performance are features.
* **Polishing.** Good code does not yield once at a time. They come after iterations until no extra can be simplified or trimmed.

These preferences do not authorize sending messages, publishing, or pushing
changes. Routine local implementation, testing, and documentation are authorized
by the task and do not require repeated confirmation.

## Verification is source

`lean/` (the reference semantics, `manyan-sem`, and its proofs) is held to the
same bar as Manyan's C code. Checking is only as good as what checks it:
a wrong reference passes wrong checkers.

* Changes to `lean/` get the same care, review, tests and commit discipline
  as `manyan.c`.
* Proofs must build. Any change to the evaluator, parser or search runs
  them (`make test-sem`, which builds `proofs-sem`), and a commit that says
  they build must have built them. A proof module is built only through
  `lean/Manyanlib/Ref/Audit.lean`, which lists the headline theorems and fails if one
  rests on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`;
  a new headline theorem goes there, and its statement is read in full.
* When the two disagree, neither wins by default: find which one is wrong
  against TLA⁺'s semantics and SANY/TLC's documented behavior, then fix
  that one and add a case that pins it.
* Where TLC is wrong against TLA⁺, Manyan answers as TLC by default and
  as `manyan-sem` with `-strict`; TLC's crashes are not copied. Such a
  case is two tests in `tests/spec`: `NAME.tla` with `\* options:
  -strict` and a `\* semantics: WHY` line, and its twin `NAME_tlc.tla`,
  which must match TLC. Add its row, and its details, to the table in `docs/strict.md`.
* A feature lands in both, or the gap is written down where readers will
  see it (`lean/README.md`).
* `manyan-sem` answers `unknown` rather than guess. Its tests (`tests/ref`,
  `make mutants-sem`, `make fuzz-sem`, `make fuzz-model`) gate pushes as
  Manyan's tests do.

## Design before build

* A new feature gets its design spec before its implementation:
  `specs/FEATURE/Module.tla`, with configs whose invariants are the
  feature's user-visible guarantees, and a row in `specs/README.md`. It
  lands first; the implementation PR links it.
* `make test-specs` and `make test-specs-tlc` must pass (CI: `specs.yml`).

## Specular analysis

[Specular](https://github.com/specular-org/Specular) models the search
engine from the code in TLA⁺, checks the models (with Manyan as its
checker), and reproduces what they find. `lean/` covers what an
expression means; Specular covers what neither it nor `tests/spec`
reaches: workers, `-coordinator`/`-join`, `-metadir`, checkpoints,
`-jit`, and how a check ends.

* Run it before each minor release, and after a change to any of those.
  It needs about 20 GB of disk and runs for hours, so use a host other
  than a laptop that is also gating:
  `SPECULAR_TLC_BACKEND=manyan specular run --keep-original
  --tlc-memory-limit=2G --tlc-worker-limit=2
  --guidance=$PWD/docs/specular-guidance.md --artifact=$PWD
  "manyan|soasme/manyan|C|TLC (TLA+ model checker)"`.
* Its findings are leads, not facts. Confirm each one yourself with a
  test in the suites (`tests/spec`, `tests/recover_runner.py`,
  `tests/worker_death.py`, `make test-jit`) that fails on the last
  release, then fix it. A finding that depends on a choice (TLC's
  behavior against the book's, a limit of the protocol) goes to the user.
* A second guidance, `docs/specular-guidance-semantics.md`, points Specular at
  what a specification means (parser, levels, evaluator, modules, config,
  liveness, `-strict`), with TLC 7c00e6c and `manyan-sem` as its oracles. Run
  it with plain TLC as the checker (`specular run --confirm-first=continue`),
  after a change to any of those. The first run (2026-12-21) cost about $140
  and 13 hours, and found 46 defects.
* The models it built are in `tests/tla` (`SemEvaluator`, `SemSearch`,
  `Sem`, `SemMC`; the `MCSem*` files are their configurations). `make
  test-tla` checks them in Manyan and in TLC. A `\* expect: NAME violated`
  line marks a hunt: a defect of 0.32.3 that the model must still see, so
  that its invariant stays non-vacuous. When a defect is fixed in the code,
  repair the model (`Repairs`) to match, and move the hunt to a repaired
  configuration. Models drift from `manyan.c` unless someone changes both.
* Add each bug it found to `docs/specular.md`, one row per bug, as the page
  says (issue, fix, release, models), and keep its models under
  `.specular/specs/`.
* Then tune `docs/specular-guidance.md`: add what was fixed to its known
  incidents, drop questions the suites now answer, and add what the run
  missed. Note where `tests/tla` has drifted from `manyan.c`.

## Workflow

* Commit as often as you can when you made progress.
* Docs, TLA+ Models, Tests, Examples should not break and benchmarks has no degradation before push or release or releasing a new version unless user accepts.
* Commit message should come with a brief of test or bench results.
* A pull request does not edit CHANGELOG.md. Before a release, the agent that
  releases writes the release's entries at once, from what was merged.
* Before tagging and pushing a release, re-measure `docs/benchmark.md` at the
  release commit on CI (`gh workflow run bench.yml --ref <release branch>`,
  which runs `make bench`) and commit the report it gives.
  Stop at any bench issue (a regression against the release before, which the
  report times on the same machine, a wrong or
  failing program, an engine that cannot be measured) and report it instead
  of tagging.
* Bump SCHEDULED_REF and FUZZTLA_REV in .github/workflows/fuzztla.yml.
