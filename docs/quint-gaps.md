# Quint gaps

What `quint verify` and `quint run` do through TLC or Apalache that Manyan does
not yet do (#2155), measured on Quint 0.35.1 with its Apalache 0.62.4 and
Manyan 0.40.2. Manyan is before 1.0, so the commands here can change.

There is no `quint verify --backend manyan` today. Quint's `--backend` takes
`apalache`, `tlc` or `veil`, and neither repository has the proof of concept
that [roadmap.md](roadmap.md) names. What exists is the IR in
[frontend.md](frontend.md), Manyan's own `-symbolic` (see
[apalache-gaps.md](apalache-gaps.md)) and `-simulate`.

## What Quint calls

| Path | What Quint sends | What it reads back |
|---|---|---|
| `verify` (Apalache) | gRPC `CmdExecutor/Run` with `cmd: CHECK` and a JSON config to `--server-endpoint` (default `localhost:8822`, a server it starts if none answers). The config holds the flattened module as Quint's JSON IR with its types (`source`), and `checker`: `length` (`--max-steps`), `init`, `next`, `inv`, `temporal`, `tuning."search.simulation"` (`--random-transitions`), over `--apalache-config`. `--inductive-invariant` is three such calls: `q::init` against `q::inductiveInv` with length 0; `q::inductiveInv` as init, one step, the same invariant; with `--invariant`, a third with `q::inv`, length 0 | `success`, or `PASS_FAILURE` with `BoundedChecker` `Error` or `Deadlock` and the counterexample in ITF (`vars`, `states`, `loop`); other failures are errors. Quint reads the last state to say which invariants failed, and writes the trace to `--out-itf` |
| `verify --backend tlc` | The same call with `cmd: TLA`, for the module as TLA+ text. Quint writes `INIT q_init`, `NEXT q_step`, `INVARIANT q_inv` (if any) and `PROPERTY q_temporalProps` (with `--temporal`), and runs `java tlc2.TLC -deadlock -workers auto` from Apalache's jar | The exit status only: 0 is ok, 10 to 14 a violation, else an error. `--max-steps`, `--random-transitions`, `--out-itf` and `--inductive-invariant` are read and not used |
| `run` | Nothing: Quint's own simulator (Rust, or TypeScript) runs in process, so neither TLC nor Apalache is called | ITF from the simulator's own states, with `mbt::actionTaken` and `mbt::nondetPicks` under `--mbt` |
| `compile --target tlaplus` | The `TLA` call of the TLC path | The text |

Quint exits 0 on `[ok]` and 1 on anything else, a violation included.

## How Manyan is measured

The cases are the 77 `.qnt` files of `examples/` (default main module) and the
77 single-line `quint verify` commands of `quint/integration-tests/verification.md`:
154 in all. 13 of them use `--observation`, `--search-observations`,
`--no-invariant` or `--inductive-invariant`, which `quint compile` has no flag
for, so no TLA+ text carries them: they are not counted (rows 4, 10 and 12). Of the other 141, 100 compile to
TLA+.

```sh
F=examples/classic/distributed/TeachingConcurrency/mutex.qnt        # in Quint's repository
quint compile --target tlaplus $F --out mutex.tla                    # add --main, --invariant, --temporal
printf 'INIT q_init\nNEXT q_step\n' > mutex.cfg                      # INVARIANT q_inv, PROPERTY q_temporalProps
manyan -config mutex.cfg -deadlock mutex                             # explicit state, as TLC runs it
manyan -config mutex.cfg -deadlock mutex                             # Apalache and Variants are built in
manyan -symbolic -length 10 -config mutex.cfg mutex                  # bounded, as Apalache runs it
manyan -simulate num=1000 -depth 20 -config mutex.cfg -deadlock mutex   # against quint run
quint verify --backend tlc $F                                        # reference A
quint verify $F                                                      # reference B
quint run --max-samples=1000 --max-steps=20 --seed=1 $F              # reference C
```

A case is decided when the reference gives `[ok]` or `[violation]`; a timeout
(70 s for TLC, 50 s for Apalache), an error, or a TLC crash is not a verdict.
Temporal properties are counted on the TLC path only: Quint asks for a
confirmation before it gives them to Apalache.

| | Reference | Manyan | Decided (ok, violation) | Same verdict |
|---|---|---|---:|---:|
| A | `verify --backend tlc` | `manyan` on Quint's TLA+, as shipped in 0.40.2 | 71 (48, 23; 45 temporal) | **0 of 71** |
| A | the same | the same, with Apalache's `Variants.tla` on `-DTLA-Library` | 71 | **71 of 71** |
| A | the same, the cases rebuilt from Quint 0.35.1's repository | `manyan` 0.40.3, with `Apalache` and `Variants` built in | 72 (48, 24; 41 temporal) | **72 of 72** |
| A | the same 72 | `manyan -backend tlc`, which gives TLC both modules | 72 | **72 of 72** |
| B | `verify` (Apalache) | `-symbolic -length` of `--max-steps` | 40 (34, 6) | **36 of 40** |
| C | `run`, 1000 samples of 20 steps | `-simulate num=1000 -depth 20`, as shipped | 41 (37, 4) | **0 of 41** |
| C | the same | the same, with `Variants.tla` | 41 | **33 of 41** |

Every module Quint writes extends `Apalache` and `Variants`. Manyan 0.40.2
reported `Cannot find source file for module Variants` for all of them; with
Apalache's `Variants.tla` (in `tla2sany/StandardModules/` of its jar) found,
every decided case of A gave TLC's verdict. Both modules are now built in
([std.md](std.md#apalache-and-variants)), and `-backend` gives them to a checker
with a library path, so the first rows of A are from before that. A is
measured again on the cases that `quint/integration-tests/verification.md` and
`examples/` of Quint 0.35.1 hold, with the arguments of
`examples/.scripts/run-example.sh`: 72 are decided, against 71 of the rows
above, which were not kept with their case list, so one case is in this count
that was not in that. Every one is the same verdict as Quint's, 48 ok and 24
violations, with `manyan` and with `manyan -backend tlc`. C is not measured
again: its rows are from 0.40.2.

### Mismatches

| Count | Case | Smallest example | Why |
|---|---|---|---|
| A, C | every module, in 0.40.2 | `examples/language-features/booleans.qnt` | `EXTENDS ... Variants` was not found in explicit state; it is built in now |
| B | `lists.qnt` | `List().indices() == Set()` in `lists.qnt:19`: TLA+ `DOMAIN (<<>>)` | `-symbolic` reads types from the text, where `<<>>` has none; Apalache has them from Quint's IR |
| B | `tuples.qnt` | `Set((1, 4), (2, 3)).map(((p, g)) => p + g)` (`val` in a module with `init`, `step`): `quintTupledLambdaParam[2]` | Snowcat port: `Cannot apply the function to its argument` |
| B | `option.qnt` | the module | `-symbolic` refuses: `cannot combine an integer and a function in one value` (`List[Option[int]]` with a polymorphic `match`) |
| B | `tlcNameCollision.qnt` | `--invariant inv` | Quint's TLA+ path refuses names that collide in TLA+ (QNT410); Apalache through the IR takes them |
| C | `defaultOpNames.qnt` (4 cases), `importFrom.qnt`, `instancesFrom.qnt` | a module with no state variable | `The initial predicate q_init cannot be a constant`, as TLC's |
| C | `bankTest.qnt` | the module | TLC's `unexpected exception`, as TLC's |
| C | `quintDefinedBuiltins.qnt` | `--invariant=foldrIsFoldl --max-steps=0`, an invariant that is `false` | `The invariant of q_inv is equal to FALSE`, as TLC's; Apalache reports the violation at length 0 |

The cases the references do not decide are 42 errors (mostly a default main
module with no `init` or `step`, or a `const` the configuration does not give),
18 TLC failures and 10 timeouts. Of the cases TLC times out on, Manyan times out
on all 10 within 60 s.

## Path by flag

"Works" is measured above or by the evidence command. The small modules the
evidence uses:

```quint
module counter {
  var n: int
  action init = n' = 0
  action step = n' = n + 1
  val below50 = n < 50
  val atMost3 = n <= 3
  val seven = n == 7
}
```

```quint
module indinv {
  var n: int
  action init = n' = 0
  action step = n' = if (n < 5) n + 1 else 0
  val weak = n.in(0.to(3))
}
```

| # | Flag | Paths | Manyan today | Evidence |
|--:|---|---|---|---|
| 1 | `--main`, `--init`, `--step` | all | works: the names reach `q_init` and `q_step`; 37 decided cases of A have `--main`, 3 have `--step` | row A |
| 2 | `--invariant`, `--invariants` | all | works for the verdict: one `q_inv` | row A |
| 3 | which invariant failed | `verify`, `run` | partly: Quint evaluates each on the last ITF state, which `-run-dir D` writes from an explicit check (row 20); Quint is not handed it | `manyan -run-dir D -config M.cfg M` |
| 4 | `--no-invariant` | `verify`, `run` | gap: `quint compile` has no such flag, so the TLA+ text cannot say it | `quint compile --help \| grep -c no-invariant` is 0 |
| 5 | `--temporal` | TLC | works: 45 decided cases | row A |
| 6 | `--temporal` | Apalache | no meaning: Quint asks to confirm, and calls it experimental | `quint verify --temporal P FILE.qnt` |
| 7 | `--max-steps` | Apalache | works: `-symbolic -length N` | row B; `counter.qnt` below: `-length 3` is ok, `-length 4` a violation |
| 8 | `--max-steps` | TLC | no meaning: TLC ignores it, and so does `manyan` | `quint verify --backend tlc --max-steps=10` on `n < 50` is a violation |
| 9 | `--max-steps` | explicit state | works: `-length N` explores behaviors of at most N steps, with any number of workers, and says the search was bounded; through `-backend` a TLC-family checker is given it as a constraint ([backends.md](backends.md#options-that-depend-on-the-checker)). `-dfid K+1` also bounds a search to K steps, with one worker | `counter.qnt`: `-length 3` is ok, `-length 4` a violation; TLC and tlc-rs the same |
| 10 | `--inductive-invariant` | Apalache | gap: no flag for the three checks | `quint verify --inductive-invariant=weak indinv.qnt` is a violation at `n = 3` |
| 11 | `--inductive-invariant` | TLC | no meaning: Quint ignores it, and prints `[ok]` for a set that is not inductive | the same with `--backend tlc` |
| 12 | `--observation`, `--search-observations` | both | gap: the TLA+ has no `q_noObservation<N>`, the invariant Quint checks for an observation; `_POSSIBLE` does not stop at its first witness | `quint compile --target tlaplus --observation two` is an unknown argument |
| 13 | `--witnesses` | `run` (deprecated for `--observation`) | gap: as 12 | `quint run counter.qnt --witnesses=seven` |
| 14 | `--random-transitions` | Apalache | gap: explicit `-simulate` is a random run; `-symbolic` has no such mode, and `-symbolic -simulate` runs the whole check | `manyan -symbolic -simulate num=5 -length 5` |
| 15 | `--server-endpoint` | both | gap: Manyan has no server | |
| 16 | `--backend manyan` | | gap: `Choices: "apalache", "tlc", "veil"` | `quint verify --backend manyan counter.qnt` |
| 17 | `--apalache-config`, `--apalache-version`, `--tlc-config` | | no meaning: tuning of the other tools; `-workers` is the TLC option Manyan shares | |
| 18 | `--out-itf` | Apalache | works with `-symbolic -run-dir D`: `D/violation.itf.json` is Apalache's, but for its description | `violateOnFive.qnt` (Quint's tests), compared as JSON |
| 19 | `--out-itf` | TLC | no meaning: Quint writes none | `verify.ts` reads `outItf` on the Apalache path only |
| 20 | `--out-itf` | explicit state | works: `-run-dir D` writes `D/violation.itf.json` from an explicit check, and from TLC, tlc-rs and bbcvc-tla-rs through `-backend`; each value by its shape, with no `varTypes` ([manual.md](manual.md#counterexamples-in-itf)) | `violateOnFive.qnt`: the same 5 states as Quint's own `--out-itf`, compared as JSON |
| 21 | `--mbt` with `--out-itf` | `run` | gap: Python's and JavaScript's `mbt.to_itf` write `mbt::actionTaken` and `mbt::nondetPicks`, the command does not | [manual.md](manual.md#model-based-testing) |
| 22 | `--max-samples`, `--max-steps`, `--n-traces` | `run` | works for the verdict: `-simulate num= -depth`, 33 of 41 | row C |
| 23 | `--seed` | `run` | no meaning: another random generator, so no trace of Quint's is reproduced | |
| 24 | exit status | all | works: Manyan's 12 and 13 are in Quint's TLC range 10 to 14 | `manyan -config M.cfg M; echo $?` |
| 25 | `[ok]`, `[violation]` and the trace in Quint's form | all | gap: Manyan prints TLC's report | |
| 26 | a module with no state variable, or an invariant that is a constant | `run`, Apalache | gap: TLC's `q_init cannot be a constant`; Quint and Apalache take it | `defaultOpNames.qnt`, see the mismatches |
| 27 | names that collide in TLA+ (QNT410) | Apalache | gap: the TLA+ path refuses them, Apalache through the IR takes them | `tlcNameCollision.qnt` |
| 28 | `Variants` in explicit state | TLC, `run` | works: built in; A is 72 of 72 | row A |

28 rows: 8 work, 6 have no meaning, 14 are gaps.

## Plan

Each step names the rows it closes and the count it raises (A, B, C of the
table). Counts after a step that is not built are expected, not measured.

1. **`Variants` in explicit state.** Built: `Apalache` and `Variants` load with
   no `-DTLA-Library`, and `-backend` gives them to a checker with a library
   path. Row 28. A: 0 to 71 of 71 (72 of 72 measured again). C: 0 to 33 of 41,
   expected, not measured again.
2. **`manyan quint verify FILE.qnt [Quint's flags]`.** Run `quint compile
   --target tlaplus`, write the configuration, check, and print Quint's lines
   (`[ok]`, `[violation]`, the trace) with its exit status (0, else 1). It reads
   `--main`, `--init`, `--step`, `--invariant`, `--temporal` and `--max-steps`,
   and gives the bound as `-symbolic -length K` where the module is typed, else
   `-length K`. Rows 9 and 25. A, B, C: no change.
3. **Explicit ITF.** Built: `-run-dir D` writes an explicit check's trace, and
   a TLC-family checker's through `-backend`, in ITF, each value by its shape, not
   from the `@type` annotations of Quint's TLA+. Left: the command's `--out-itf`
   and `--mbt` (`mbt::actionTaken`, `mbt::nondetPicks`).
   Quint's reading of the last state then names the invariants that failed.
   Rows 3, 20 and 21.
4. **A module with no state variable.** Check it the way Apalache does
   (`-symbolic`, length 0) where TLC refuses, and a constant `false` invariant
   too. Row 26. C: 33 to 40 of 41; `bankTest.qnt` is a crash of TLC's, and stays.
5. **Read Quint's JSON IR** (`quint compile --target json`, as the `source` of
   a `CHECK`) through the IR of [frontend.md](frontend.md), with its types.
   The module then carries what no TLA+ text does: names that collide, types
   of `<<>>` and of tuples, `q::inductiveInv`, `q_noObservation<N>`, and no
   invariant. Rows 4 and 27. B: 36 to 40 of 40 (`lists`, `tuples`, `option` and
   `tlcNameCollision` are the four cases; that the IR's types give the verdict
   is not yet shown).
6. **`--inductive-invariant`.** The three checks as Quint makes them. With
   finite domains, explicit state takes the states that meet the invariant as
   `Init`; without them, `-symbolic`. Row 10. 4 of the 13 cases left out of the
   count use it.
7. **Observations, witnesses, random transitions.** `--observation` as the
   invariant `not O`, in rounds for `--search-observations`, as Quint does; a
   random choice of transition in `-symbolic` for `--random-transitions`.
   Rows 12, 13 and 14. 8 of the 13 cases left out use only observations, and
   enter the counts; the 13th uses `--no-invariant` (step 5).
8. **A server for Apalache's `CmdExecutor`** (`CHECK` and `TLA`), so
   `quint verify --server-endpoint=HOST:PORT` reaches Manyan with no change to
   Quint. It answers the Apalache path only: the TLC path still starts java.
   Row 15.

After step 8, 13 of the 14 gaps are closed. Row 16 needs `manyan` in Quint's
list of backends, which is for Quint to decide; steps 2 and 8 give the same
result to a user. A, B and C stand at 71 of 71, 40 of 40 and 40 of 41.

The design of the protocol between Quint and Manyan, and its guarantees, are
in [specs/quint-bridge](../specs/quint-bridge/QuintBridge.tla). It is a design:
none of steps 2 to 8 is built.

## What is not measured

- Timing. The runs shared 4 cores, and a case that hit a timeout is left out.
- `--search-observations` rounds and the `veil` backend.
- A: the TLC of Apalache's jar is the reference, not Manyan's `-backend tlc`.
- The verdict alone: counts, traces and their shortest are not compared.
- C samples: a violation that 1000 samples miss would read as a mismatch;
  none did here.
