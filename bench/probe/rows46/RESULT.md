# Rows 4, 6 and 47 recount (read-only)

Rows and convention as `bench/probe/sem-recount/recount.md` at `db8a77e93` (rows 4 and 6, convention), `recount4.md` (row 47) and run5.sh / RESULT.md of `origin/probe/sem-recount-5`. A row is full when every definite answer (model not unknown/undefined/error) has a proof line `proved` or `proved as written`. A wrapping row (ASSUME) is partial when an uncovered definite answer comes from the wrapper itself rather than from what it wraps; an uncovered definite answer from a wrapped construct is charged to that construct's row.

No source changed. Only `bench/probe/rows46/` is on the branch.

## Setup

- `cat lean-toolchain` = `leanprover/lean4:v4.34.1` on both trees (main's is v4.34.0, so it was not used). Lean installed from the GitHub release tarball; `lean --version` before and after each build = `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)` (`build-lf.log`, `build-sf.log`).
- **lean-fast** = `3242f09f82565574dc0f2582db3bf81304852804`; **sem-forms2** = `bdcb309ad3e1d10f236282dc947ca6b951e566eb`. Each checked out as is, no merge needed (both already pin 4.34.1). `lake build Manyanlib.Ref.Audit Manyanlib manyan-sem`: exit 0 on both (270 jobs), so every `#assert_axioms` of `Ref/Audit.lean` holds on both.
- Probes: `probes.txt`, 109 lines. `runall.sh TREE OUTDIR` runs each line, on each tree, in four positions through `manyan-sem model` and `manyan-sem proof` (as run5.sh / runinv.sh do): **invariant** (`I == E`, VARIABLE n over 1..3), **ASSUME** (`ASSUME E`, only lines without `n`: 78 of 109), **action** (`Next == n < 3 /\ n' = n + 1 /\ (E)`, `CHECK_DEADLOCK TRUE`: a true E gives `deadlock 3`, a false E `deadlock 1`), and **value** (bare expression, `manyan-sem` and `manyan-sem proof -values`, lines without `n`). Raw outputs: `lf/` and `sf/` (`inv.out assume.out action.out value.in value.out proofvalues.out`). `analyze.py DIR` makes the tables (`tables-lf.md`, `tables-sf.md`), which are reproduced below.
- Forms covered: the old three; `x \in S` with S finite, empty, Nat; one-point `x = e` with x in e and not; nested `\A\E` and `\E\A`; `\E` with no one-point conjunct (`x > 5`, `x # 1`, `x = 1 \/ x = 2`); a bound variable shadowed by a LET and a LET shadowed by a bound variable; the bound variable in a function, record, tuple; negation; `\E x : TRUE`, `\A x : FALSE`; CHOOSE: `(CHOOSE x : TRUE) = (CHOOSE x : TRUE)`, renamed bound variable, `CHOOSE x : x \in S /\ P` with S finite and Nat, CHOOSE in a function value, a record, a tuple; extras hunting near misses (out-of-domain application, `1 \div 0`, extensionally equal predicates, empty-set CHOOSE). Lines 79-81 are bounded controls (rows 3, 5).
- TLC: `manyan -backend tlc` (built from main, TLC installed by the backend), `runtlc.sh`, output `tlc.out` (invariant and ASSUME positions). TLC refuses every unbounded form: `TLC attempted to evaluate an unbounded \E / \A / CHOOSE` (every line of rows 4 and 6 except the shadowing ones, `\E n : n = 2` and the precedence error, which fail earlier with `Parsing or semantic analysis failed`). Only the three bounded controls are TLC-checkable: 79 no error, 80 invariant/assumption false, 81 no error: same as the model. So no row 4 / row 6 answer could be cross-checked by TLC; each definite answer was checked by hand (below).

## Result

| row | lean-fast `3242f09f8` | sem-forms2 `bdcb309ad` |
|---|---|---|
| 4 unbounded \A \E | **full** (78 definite answers, all proved) | **full** (78, all proved) |
| 6 unbounded CHOOSE | **partial** (76 definite, 24 uncovered: 6 inputs x 4 positions) | **partial** (same 24) |
| 47 ASSUME | **full from these probes** (41 definite ASSUME answers, 6 uncovered, all from CHOOSE, charged to row 6) | same |

- Row 4 was open-only in recount.md (`\A x : x = x` and `\E x : x = 1` unknown). On both trees now, `\E x : x = 1`, the one-point forms (x not in e), and finite-set forms whose body is decided (`\E x : x \in {1, 2} /\ x > 1`, `\A x : x \in {1, 2} => x > 1`, `\E x : x \in {} /\ TRUE`) are decided and `proved` (`\E x : x \in {}` alone is unknown); every form without a one-point or finite-`\in` conjunct (`\A x : x = x`, `\E x : x > 5`, `\E x : TRUE`, `\A x : FALSE`, nested, x in e, Nat) is `unknown` (open). Model never gives a definite answer it cannot prove. Differences between the trees: only the wording `proved` (lean-fast) vs `proved as written` (sem-forms2) on the decided forms, and the reason on open ones in value mode (`not of the fragment` vs `manyan-sem leaves it open`), both open.
- Row 6: definite answers are given and proved for one-point CHOOSE (`CHOOSE x : x = 1`, renamed, in a function value, a record, a tuple, `CHOOSE f : f = [...]`) and for `CHOOSE x : x \in S /\ P` with S finite and exactly one witness. **Smallest uncovered definite input: `(CHOOSE x : TRUE) = (CHOOSE x : TRUE)`**: model holds / TRUE, proof `not proved: CHOOSE x : TRUE is not of the fragment`, in all four positions, both trees. Same for `(CHOOSE x : x = x) = (CHOOSE x : x = x)`, `(CHOOSE x : x # x) = ...`, `(CHOOSE x : x \in {}) = ...`, `(CHOOSE x : x \in Nat) = ...` and `(CHOOSE x : TRUE) # (CHOOSE x : TRUE)` (FALSE). **Charged to row 6** (the CHOOSE with several or no witnesses is what leaves the fragment; the wrapper, invariant/action/ASSUME/value, takes no part: same line in all four positions).
- Row 47: the ASSUME position has 41 definite answers; the 6 uncovered are exactly the six inputs above, each charged to row 6 by the convention, and the ASSUME-specific part (an assumption with decided one-point / finite forms, `assume FALSE` for a false one) is always proved. So ASSUME is full from these probes on both trees; the recount-4 caveats for 47 (rows 43, 44, `LetRecursive`) are not exercised here.
- Not a near miss, noted: the shadowing inputs `LET x == 2 IN \E x : x = 3` (36), `LET x == 2 IN \E x : x = 2` (41), `LET x == 1 IN (CHOOSE x : x = 2) = 2` (75) are answered TRUE/`assumptions hold` (proved) in ASSUME and value position, i.e. with lexical shadowing, but `undefined: x, which I binds where P has it already` in invariant/action position (lines 35-37, 41, 75, 95 `\E n : n = 2`). TLC/SANY rejects all of them (`Parsing or semantic analysis failed`: multiply-defined symbol), so TLA+ gives no value to compare with. The wrapper-dependent answer is the only inconsistency seen.

## Near misses

**None found** on either tree. Every one of the definite answers (78 in row 4, 76 in row 6, 12 controls, per tree) was checked by hand against TLA+ semantics; all agree. The ones most likely to go wrong, and why they are right: `\E x : x = <<1>>[2]` and `\E x : x = 1 \div 0` hold (an out-of-domain application is an unspecified value, and x can be it); `\E x : x = 1 /\ (1 \div 0) = (1 \div 0)` holds (reflexivity); `\E x : x = x /\ x = 1` is unknown (open; TLA+ TRUE); `\E x : x \in {} /\ TRUE`, `\E x : x = n /\ x # n`, `\E x : x = 1 /\ x = 2`, `~(\E x : x = 1)` violated; `(CHOOSE x : x \in {}) = (CHOOSE x : x \in {})` holds (same expression, same value); `(CHOOSE x : TRUE) # (CHOOSE x : TRUE)` violated; `(CHOOSE x : x = 1) = (CHOOSE x : x = 2)` violated (1 # 2); `(CHOOSE x : x \in {1, 2} /\ x > 0) = 1` unknown (several witnesses), and the extensional-equality inputs (104, 105) unknown (TLA+ TRUE, open, not wrong).

## Tables, lean-fast `3242f09f8`

Definite answers only; unknown/undefined/error answers are open (counted as covered) and are in `lf/*.out`.

#### Row 4: unbounded \A \E

| # | input | position | model answer | proof line | covered? |
|---|---|---|---|---|---|
| 2 | `\E x : x = 1` | invariant | holds | proved | yes |
| 2 | `\E x : x = 1` | ASSUME | assumptions hold | proved | yes |
| 2 | `\E x : x = 1` | action | deadlock 3 | proved | yes |
| 2 | `\E x : x = 1` | value | TRUE | proved | yes |
| 3 | `\E x : x \in {1, 2} /\ x > 1` | invariant | holds | proved | yes |
| 3 | `\E x : x \in {1, 2} /\ x > 1` | ASSUME | assumptions hold | proved | yes |
| 3 | `\E x : x \in {1, 2} /\ x > 1` | action | deadlock 3 | proved | yes |
| 3 | `\E x : x \in {1, 2} /\ x > 1` | value | TRUE | proved | yes |
| 4 | `\A x : x \in {1, 2} => x > 0` | invariant | holds | proved | yes |
| 4 | `\A x : x \in {1, 2} => x > 0` | ASSUME | assumptions hold | proved | yes |
| 4 | `\A x : x \in {1, 2} => x > 0` | action | deadlock 3 | proved | yes |
| 4 | `\A x : x \in {1, 2} => x > 0` | value | TRUE | proved | yes |
| 5 | `\A x : x \in {1, 2} => x > 1` | invariant | invariant I 1 | proved | yes |
| 5 | `\A x : x \in {1, 2} => x > 1` | ASSUME | assume FALSE | proved | yes |
| 5 | `\A x : x \in {1, 2} => x > 1` | action | deadlock 1 | proved | yes |
| 5 | `\A x : x \in {1, 2} => x > 1` | value | FALSE | proved | yes |
| 7 | `\A x : x \in {} => FALSE` | invariant | holds | proved | yes |
| 7 | `\A x : x \in {} => FALSE` | ASSUME | assumptions hold | proved | yes |
| 7 | `\A x : x \in {} => FALSE` | action | deadlock 3 | proved | yes |
| 7 | `\A x : x \in {} => FALSE` | value | TRUE | proved | yes |
| 11 | `\E x : x = 1 /\ n > 0` | invariant | holds | proved | yes |
| 11 | `\E x : x = 1 /\ n > 0` | action | deadlock 3 | proved | yes |
| 12 | `\E x : x = n` | invariant | holds | proved | yes |
| 12 | `\E x : x = n` | action | deadlock 3 | proved | yes |
| 16 | `\E x : x = 1 /\ x = 2` | invariant | invariant I 1 | proved | yes |
| 16 | `\E x : x = 1 /\ x = 2` | ASSUME | assume FALSE | proved | yes |
| 16 | `\E x : x = 1 /\ x = 2` | action | deadlock 1 | proved | yes |
| 16 | `\E x : x = 1 /\ x = 2` | value | FALSE | proved | yes |
| 17 | `\E x : x = 1 /\ x > 0` | invariant | holds | proved | yes |
| 17 | `\E x : x = 1 /\ x > 0` | ASSUME | assumptions hold | proved | yes |
| 17 | `\E x : x = 1 /\ x > 0` | action | deadlock 3 | proved | yes |
| 17 | `\E x : x = 1 /\ x > 0` | value | TRUE | proved | yes |
| 31 | `~(\E x : x = 1)` | invariant | invariant I 1 | proved | yes |
| 31 | `~(\E x : x = 1)` | ASSUME | assume FALSE | proved | yes |
| 31 | `~(\E x : x = 1)` | action | deadlock 1 | proved | yes |
| 31 | `~(\E x : x = 1)` | value | FALSE | proved | yes |
| 36 | `LET x == 2 IN \E x : x = 3` | ASSUME | assumptions hold | proved | yes |
| 36 | `LET x == 2 IN \E x : x = 3` | value | TRUE | proved | yes |
| 39 | `LET y == 1 IN \E x : x = y` | invariant | holds | proved | yes |
| 39 | `LET y == 1 IN \E x : x = y` | ASSUME | assumptions hold | proved | yes |
| 39 | `LET y == 1 IN \E x : x = y` | action | deadlock 3 | proved | yes |
| 39 | `LET y == 1 IN \E x : x = y` | value | TRUE | proved | yes |
| 41 | `LET x == 2 IN \E x : x = 2` | ASSUME | assumptions hold | proved | yes |
| 41 | `LET x == 2 IN \E x : x = 2` | value | TRUE | proved | yes |
| 82 | `\E x : x = <<1>>[2]` | invariant | holds | proved | yes |
| 82 | `\E x : x = <<1>>[2]` | ASSUME | assumptions hold | proved | yes |
| 82 | `\E x : x = <<1>>[2]` | action | deadlock 3 | proved | yes |
| 82 | `\E x : x = <<1>>[2]` | value | TRUE | proved | yes |
| 83 | `\E x : x = 1 \div 0` | invariant | holds | proved | yes |
| 83 | `\E x : x = 1 \div 0` | ASSUME | assumptions hold | proved | yes |
| 83 | `\E x : x = 1 \div 0` | action | deadlock 3 | proved | yes |
| 83 | `\E x : x = 1 \div 0` | value | TRUE | proved | yes |
| 84 | `\E x : x = 1 /\ (1 \div 0) = (1 \div 0)` | invariant | holds | proved | yes |
| 84 | `\E x : x = 1 /\ (1 \div 0) = (1 \div 0)` | ASSUME | assumptions hold | proved | yes |
| 84 | `\E x : x = 1 /\ (1 \div 0) = (1 \div 0)` | action | deadlock 3 | proved | yes |
| 84 | `\E x : x = 1 /\ (1 \div 0) = (1 \div 0)` | value | TRUE | proved | yes |
| 88 | `\E x : x = n /\ x # n` | invariant | invariant I 1 | proved | yes |
| 88 | `\E x : x = n /\ x # n` | action | deadlock 1 | proved | yes |
| 89 | `\E x : x \in {1, 2} /\ x = 3` | invariant | invariant I 1 | proved | yes |
| 89 | `\E x : x \in {1, 2} /\ x = 3` | ASSUME | assume FALSE | proved | yes |
| 89 | `\E x : x \in {1, 2} /\ x = 3` | action | deadlock 1 | proved | yes |
| 89 | `\E x : x \in {1, 2} /\ x = 3` | value | FALSE | proved | yes |
| 91 | `\E x : x = 1 /\ \E y : y = x + 1` | invariant | holds | proved | yes |
| 91 | `\E x : x = 1 /\ \E y : y = x + 1` | ASSUME | assumptions hold | proved | yes |
| 91 | `\E x : x = 1 /\ \E y : y = x + 1` | action | deadlock 3 | proved | yes |
| 91 | `\E x : x = 1 /\ \E y : y = x + 1` | value | TRUE | proved | yes |
| 94 | `\E x : x = CHOOSE y : y \in {}` | invariant | holds | proved | yes |
| 94 | `\E x : x = CHOOSE y : y \in {}` | ASSUME | assumptions hold | proved | yes |
| 94 | `\E x : x = CHOOSE y : y \in {}` | action | deadlock 3 | proved | yes |
| 94 | `\E x : x = CHOOSE y : y \in {}` | value | TRUE | proved | yes |
| 98 | `\E x : x \in {} /\ TRUE` | invariant | invariant I 1 | proved | yes |
| 98 | `\E x : x \in {} /\ TRUE` | ASSUME | assume FALSE | proved | yes |
| 98 | `\E x : x \in {} /\ TRUE` | action | deadlock 1 | proved | yes |
| 98 | `\E x : x \in {} /\ TRUE` | value | FALSE | proved | yes |
| 99 | `\E x : x = 1 /\ (CHOOSE y : y = x + 1) = 2` | invariant | holds | proved | yes |
| 99 | `\E x : x = 1 /\ (CHOOSE y : y = x + 1) = 2` | ASSUME | assumptions hold | proved | yes |
| 99 | `\E x : x = 1 /\ (CHOOSE y : y = x + 1) = 2` | action | deadlock 3 | proved | yes |
| 99 | `\E x : x = 1 /\ (CHOOSE y : y = x + 1) = 2` | value | TRUE | proved | yes |

78 definite answers, 0 uncovered; 186 answers unknown/undefined/error (open, count as covered; in the raw outputs).

#### Row 6: unbounded CHOOSE

| # | input | position | model answer | proof line | covered? |
|---|---|---|---|---|---|
| 51 | `(CHOOSE x : TRUE) = (CHOOSE x : TRUE)` | invariant | holds | not proved: CHOOSE x : TRUE is not of the fragment | **NO** |
| 51 | `(CHOOSE x : TRUE) = (CHOOSE x : TRUE)` | ASSUME | assumptions hold | not proved: CHOOSE x : TRUE is not of the fragment | **NO** |
| 51 | `(CHOOSE x : TRUE) = (CHOOSE x : TRUE)` | action | deadlock 3 | not proved: CHOOSE x : TRUE in the next-state action is not of the fragment | **NO** |
| 51 | `(CHOOSE x : TRUE) = (CHOOSE x : TRUE)` | value | TRUE | not proved: not of the fragment | **NO** |
| 53 | `(CHOOSE x : x = 1) = 1` | invariant | holds | proved | yes |
| 53 | `(CHOOSE x : x = 1) = 1` | ASSUME | assumptions hold | proved | yes |
| 53 | `(CHOOSE x : x = 1) = 1` | action | deadlock 3 | proved | yes |
| 53 | `(CHOOSE x : x = 1) = 1` | value | TRUE | proved | yes |
| 54 | `(CHOOSE x : x = 1) = (CHOOSE y : y = 1)` | invariant | holds | proved | yes |
| 54 | `(CHOOSE x : x = 1) = (CHOOSE y : y = 1)` | ASSUME | assumptions hold | proved | yes |
| 54 | `(CHOOSE x : x = 1) = (CHOOSE y : y = 1)` | action | deadlock 3 | proved | yes |
| 54 | `(CHOOSE x : x = 1) = (CHOOSE y : y = 1)` | value | TRUE | proved | yes |
| 56 | `(CHOOSE x : x \in {1} /\ x > 0) = 1` | invariant | holds | proved as written | yes |
| 56 | `(CHOOSE x : x \in {1} /\ x > 0) = 1` | ASSUME | assumptions hold | proved as written | yes |
| 56 | `(CHOOSE x : x \in {1} /\ x > 0) = 1` | action | deadlock 3 | proved as written | yes |
| 56 | `(CHOOSE x : x \in {1} /\ x > 0) = 1` | value | TRUE | proved | yes |
| 57 | `(CHOOSE x : x \in {1, 2} /\ x > 1) = 2` | invariant | holds | proved as written | yes |
| 57 | `(CHOOSE x : x \in {1, 2} /\ x > 1) = 2` | ASSUME | assumptions hold | proved as written | yes |
| 57 | `(CHOOSE x : x \in {1, 2} /\ x > 1) = 2` | action | deadlock 3 | proved as written | yes |
| 57 | `(CHOOSE x : x \in {1, 2} /\ x > 1) = 2` | value | TRUE | proved | yes |
| 63 | `(CHOOSE x : x = n) = n` | invariant | holds | proved | yes |
| 63 | `(CHOOSE x : x = n) = n` | action | deadlock 3 | proved | yes |
| 64 | `(CHOOSE x : x = x) = (CHOOSE x : x = x)` | invariant | holds | not proved: CHOOSE x : x = x is not of the fragment | **NO** |
| 64 | `(CHOOSE x : x = x) = (CHOOSE x : x = x)` | ASSUME | assumptions hold | not proved: CHOOSE x : x = x is not of the fragment | **NO** |
| 64 | `(CHOOSE x : x = x) = (CHOOSE x : x = x)` | action | deadlock 3 | not proved: CHOOSE x : x = x in the next-state action is not of the fragment | **NO** |
| 64 | `(CHOOSE x : x = x) = (CHOOSE x : x = x)` | value | TRUE | not proved: not of the fragment | **NO** |
| 66 | `(CHOOSE x : x # x) = (CHOOSE x : x # x)` | invariant | holds | not proved: CHOOSE x : x # x is not of the fragment | **NO** |
| 66 | `(CHOOSE x : x # x) = (CHOOSE x : x # x)` | ASSUME | assumptions hold | not proved: CHOOSE x : x # x is not of the fragment | **NO** |
| 66 | `(CHOOSE x : x # x) = (CHOOSE x : x # x)` | action | deadlock 3 | not proved: CHOOSE x : x # x in the next-state action is not of the fragment | **NO** |
| 66 | `(CHOOSE x : x # x) = (CHOOSE x : x # x)` | value | TRUE | not proved: not of the fragment | **NO** |
| 68 | `(CHOOSE x : x = 1) + 1 = 2` | invariant | holds | proved | yes |
| 68 | `(CHOOSE x : x = 1) + 1 = 2` | ASSUME | assumptions hold | proved | yes |
| 68 | `(CHOOSE x : x = 1) + 1 = 2` | action | deadlock 3 | proved | yes |
| 68 | `(CHOOSE x : x = 1) + 1 = 2` | value | TRUE | proved | yes |
| 69 | `[i \in {1, 2} |-> CHOOSE x : x = i][1] = 1` | invariant | holds | proved | yes |
| 69 | `[i \in {1, 2} |-> CHOOSE x : x = i][1] = 1` | ASSUME | assumptions hold | proved | yes |
| 69 | `[i \in {1, 2} |-> CHOOSE x : x = i][1] = 1` | action | deadlock 3 | proved | yes |
| 69 | `[i \in {1, 2} |-> CHOOSE x : x = i][1] = 1` | value | TRUE | proved | yes |
| 70 | `[i \in {1} |-> CHOOSE x : x = 1] = [i \in {1} |-> 1]` | invariant | holds | proved | yes |
| 70 | `[i \in {1} |-> CHOOSE x : x = 1] = [i \in {1} |-> 1]` | ASSUME | assumptions hold | proved | yes |
| 70 | `[i \in {1} |-> CHOOSE x : x = 1] = [i \in {1} |-> 1]` | action | deadlock 3 | proved | yes |
| 70 | `[i \in {1} |-> CHOOSE x : x = 1] = [i \in {1} |-> 1]` | value | TRUE | proved | yes |
| 71 | `(CHOOSE f : f = [i \in {1} |-> 1])[1] = 1` | invariant | holds | proved | yes |
| 71 | `(CHOOSE f : f = [i \in {1} |-> 1])[1] = 1` | ASSUME | assumptions hold | proved | yes |
| 71 | `(CHOOSE f : f = [i \in {1} |-> 1])[1] = 1` | action | deadlock 3 | proved | yes |
| 71 | `(CHOOSE f : f = [i \in {1} |-> 1])[1] = 1` | value | TRUE | proved | yes |
| 73 | `<<CHOOSE x : x = 1>> = <<1>>` | invariant | holds | proved | yes |
| 73 | `<<CHOOSE x : x = 1>> = <<1>>` | ASSUME | assumptions hold | proved | yes |
| 73 | `<<CHOOSE x : x = 1>> = <<1>>` | action | deadlock 3 | proved | yes |
| 73 | `<<CHOOSE x : x = 1>> = <<1>>` | value | TRUE | proved | yes |
| 74 | `[a |-> CHOOSE x : x = 1].a = 1` | invariant | holds | proved | yes |
| 74 | `[a |-> CHOOSE x : x = 1].a = 1` | ASSUME | assumptions hold | proved | yes |
| 74 | `[a |-> CHOOSE x : x = 1].a = 1` | action | deadlock 3 | proved | yes |
| 74 | `[a |-> CHOOSE x : x = 1].a = 1` | value | TRUE | proved | yes |
| 75 | `LET x == 1 IN (CHOOSE x : x = 2) = 2` | ASSUME | assumptions hold | proved | yes |
| 75 | `LET x == 1 IN (CHOOSE x : x = 2) = 2` | value | TRUE | proved | yes |
| 76 | `(CHOOSE x : x = 1) = (CHOOSE x : x = 2)` | invariant | invariant I 1 | proved | yes |
| 76 | `(CHOOSE x : x = 1) = (CHOOSE x : x = 2)` | ASSUME | assume FALSE | proved | yes |
| 76 | `(CHOOSE x : x = 1) = (CHOOSE x : x = 2)` | action | deadlock 1 | proved | yes |
| 76 | `(CHOOSE x : x = 1) = (CHOOSE x : x = 2)` | value | FALSE | proved | yes |
| 101 | `(CHOOSE x : x \in {}) = (CHOOSE x : x \in {})` | invariant | holds | not proved: CHOOSE x : x \in {} is not of the fragment | **NO** |
| 101 | `(CHOOSE x : x \in {}) = (CHOOSE x : x \in {})` | ASSUME | assumptions hold | not proved: CHOOSE x : x \in {} is not of the fragment | **NO** |
| 101 | `(CHOOSE x : x \in {}) = (CHOOSE x : x \in {})` | action | deadlock 3 | not proved: CHOOSE x : x \in {} in the next-state action is not of the fragment | **NO** |
| 101 | `(CHOOSE x : x \in {}) = (CHOOSE x : x \in {})` | value | TRUE | not proved: not of the fragment | **NO** |
| 103 | `(CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat)` | invariant | holds | not proved: CHOOSE x : x \in Nat is not of the fragment | **NO** |
| 103 | `(CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat)` | ASSUME | assumptions hold | not proved: CHOOSE x : x \in Nat is not of the fragment | **NO** |
| 103 | `(CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat)` | action | deadlock 3 | not proved: CHOOSE x : x \in Nat in the next-state action is not of the fragment | **NO** |
| 103 | `(CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat)` | value | TRUE | not proved: not of the fragment | **NO** |
| 106 | `(CHOOSE x : TRUE) # (CHOOSE x : TRUE)` | invariant | invariant I 1 | not proved: CHOOSE x : TRUE is not of the fragment | **NO** |
| 106 | `(CHOOSE x : TRUE) # (CHOOSE x : TRUE)` | ASSUME | assume FALSE | not proved: CHOOSE x : TRUE is not of the fragment | **NO** |
| 106 | `(CHOOSE x : TRUE) # (CHOOSE x : TRUE)` | action | deadlock 1 | not proved: CHOOSE x : TRUE in the next-state action is not of the fragment | **NO** |
| 106 | `(CHOOSE x : TRUE) # (CHOOSE x : TRUE)` | value | FALSE | not proved: not of the fragment | **NO** |
| 109 | `(CHOOSE x : x = <<1>>[2]) = <<1>>[2]` | invariant | holds | proved | yes |
| 109 | `(CHOOSE x : x = <<1>>[2]) = <<1>>[2]` | ASSUME | assumptions hold | proved | yes |
| 109 | `(CHOOSE x : x = <<1>>[2]) = <<1>>[2]` | action | deadlock 3 | proved | yes |
| 109 | `(CHOOSE x : x = <<1>>[2]) = <<1>>[2]` | value | TRUE | proved | yes |

76 definite answers, 24 uncovered; 74 answers unknown/undefined/error (open, count as covered; in the raw outputs).

#### Controls (bounded forms, rows 3 and 5)

| # | input | position | model answer | proof line | covered? |
|---|---|---|---|---|---|
| 79 | `\E x \in {1, 2} : x > 1` | invariant | holds | proved as written | yes |
| 79 | `\E x \in {1, 2} : x > 1` | ASSUME | assumptions hold | proved as written | yes |
| 79 | `\E x \in {1, 2} : x > 1` | action | deadlock 3 | proved as written | yes |
| 79 | `\E x \in {1, 2} : x > 1` | value | TRUE | proved | yes |
| 80 | `\A x \in {1, 2} : x > 1` | invariant | invariant I 1 | proved as written | yes |
| 80 | `\A x \in {1, 2} : x > 1` | ASSUME | assume FALSE | proved as written | yes |
| 80 | `\A x \in {1, 2} : x > 1` | action | deadlock 1 | proved as written | yes |
| 80 | `\A x \in {1, 2} : x > 1` | value | FALSE | proved | yes |
| 81 | `(CHOOSE x \in {1, 2} : x > 1) = 2` | invariant | holds | proved as written | yes |
| 81 | `(CHOOSE x \in {1, 2} : x > 1) = 2` | ASSUME | assumptions hold | proved as written | yes |
| 81 | `(CHOOSE x \in {1, 2} : x > 1) = 2` | action | deadlock 3 | proved as written | yes |
| 81 | `(CHOOSE x \in {1, 2} : x > 1) = 2` | value | TRUE | proved | yes |

12 definite answers, 0 uncovered; 0 answers unknown/undefined/error (open, count as covered; in the raw outputs).

#### Row 47: ASSUME (ASSUME position only)

| # | input | model answer | proof line | covered? | charged to |
|---|---|---|---|---|---|
| 2 | `\E x : x = 1` | assumptions hold | proved | yes |  |
| 3 | `\E x : x \in {1, 2} /\ x > 1` | assumptions hold | proved | yes |  |
| 4 | `\A x : x \in {1, 2} => x > 0` | assumptions hold | proved | yes |  |
| 5 | `\A x : x \in {1, 2} => x > 1` | assume FALSE | proved | yes |  |
| 7 | `\A x : x \in {} => FALSE` | assumptions hold | proved | yes |  |
| 16 | `\E x : x = 1 /\ x = 2` | assume FALSE | proved | yes |  |
| 17 | `\E x : x = 1 /\ x > 0` | assumptions hold | proved | yes |  |
| 31 | `~(\E x : x = 1)` | assume FALSE | proved | yes |  |
| 36 | `LET x == 2 IN \E x : x = 3` | assumptions hold | proved | yes |  |
| 39 | `LET y == 1 IN \E x : x = y` | assumptions hold | proved | yes |  |
| 41 | `LET x == 2 IN \E x : x = 2` | assumptions hold | proved | yes |  |
| 51 | `(CHOOSE x : TRUE) = (CHOOSE x : TRUE)` | assumptions hold | not proved: CHOOSE x : TRUE is not of the fragment | **NO** | row 6 |
| 53 | `(CHOOSE x : x = 1) = 1` | assumptions hold | proved | yes |  |
| 54 | `(CHOOSE x : x = 1) = (CHOOSE y : y = 1)` | assumptions hold | proved | yes |  |
| 56 | `(CHOOSE x : x \in {1} /\ x > 0) = 1` | assumptions hold | proved as written | yes |  |
| 57 | `(CHOOSE x : x \in {1, 2} /\ x > 1) = 2` | assumptions hold | proved as written | yes |  |
| 64 | `(CHOOSE x : x = x) = (CHOOSE x : x = x)` | assumptions hold | not proved: CHOOSE x : x = x is not of the fragment | **NO** | row 6 |
| 66 | `(CHOOSE x : x # x) = (CHOOSE x : x # x)` | assumptions hold | not proved: CHOOSE x : x # x is not of the fragment | **NO** | row 6 |
| 68 | `(CHOOSE x : x = 1) + 1 = 2` | assumptions hold | proved | yes |  |
| 69 | `[i \in {1, 2} |-> CHOOSE x : x = i][1] = 1` | assumptions hold | proved | yes |  |
| 70 | `[i \in {1} |-> CHOOSE x : x = 1] = [i \in {1} |-> 1]` | assumptions hold | proved | yes |  |
| 71 | `(CHOOSE f : f = [i \in {1} |-> 1])[1] = 1` | assumptions hold | proved | yes |  |
| 73 | `<<CHOOSE x : x = 1>> = <<1>>` | assumptions hold | proved | yes |  |
| 74 | `[a |-> CHOOSE x : x = 1].a = 1` | assumptions hold | proved | yes |  |
| 75 | `LET x == 1 IN (CHOOSE x : x = 2) = 2` | assumptions hold | proved | yes |  |
| 76 | `(CHOOSE x : x = 1) = (CHOOSE x : x = 2)` | assume FALSE | proved | yes |  |
| 79 | `\E x \in {1, 2} : x > 1` | assumptions hold | proved as written | yes |  |
| 80 | `\A x \in {1, 2} : x > 1` | assume FALSE | proved as written | yes |  |
| 81 | `(CHOOSE x \in {1, 2} : x > 1) = 2` | assumptions hold | proved as written | yes |  |
| 82 | `\E x : x = <<1>>[2]` | assumptions hold | proved | yes |  |
| 83 | `\E x : x = 1 \div 0` | assumptions hold | proved | yes |  |
| 84 | `\E x : x = 1 /\ (1 \div 0) = (1 \div 0)` | assumptions hold | proved | yes |  |
| 89 | `\E x : x \in {1, 2} /\ x = 3` | assume FALSE | proved | yes |  |
| 91 | `\E x : x = 1 /\ \E y : y = x + 1` | assumptions hold | proved | yes |  |
| 94 | `\E x : x = CHOOSE y : y \in {}` | assumptions hold | proved | yes |  |
| 98 | `\E x : x \in {} /\ TRUE` | assume FALSE | proved | yes |  |
| 99 | `\E x : x = 1 /\ (CHOOSE y : y = x + 1) = 2` | assumptions hold | proved | yes |  |
| 101 | `(CHOOSE x : x \in {}) = (CHOOSE x : x \in {})` | assumptions hold | not proved: CHOOSE x : x \in {} is not of the fragment | **NO** | row 6 |
| 103 | `(CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat)` | assumptions hold | not proved: CHOOSE x : x \in Nat is not of the fragment | **NO** | row 6 |
| 106 | `(CHOOSE x : TRUE) # (CHOOSE x : TRUE)` | assume FALSE | not proved: CHOOSE x : TRUE is not of the fragment | **NO** | row 6 |
| 109 | `(CHOOSE x : x = <<1>>[2]) = <<1>>[2]` | assumptions hold | proved | yes |  |

41 definite ASSUME answers, 6 uncovered; 63 open.

#### Summary

- row 4: 78 definite, 0 uncovered, 186 open. Uncovered: none
- row 6: 76 definite, 24 uncovered, 74 open. Uncovered: #51 (CHOOSE x : TRUE) = (CHOOSE x : TRUE) [invariant]; #51 (CHOOSE x : TRUE) = (CHOOSE x : TRUE) [ASSUME]; #51 (CHOOSE x : TRUE) = (CHOOSE x : TRUE) [action]; #51 (CHOOSE x : TRUE) = (CHOOSE x : TRUE) [value]; #64 (CHOOSE x : x = x) = (CHOOSE x : x = x) [invariant]; #64 (CHOOSE x : x = x) = (CHOOSE x : x = x) [ASSUME]; #64 (CHOOSE x : x = x) = (CHOOSE x : x = x) [action]; #64 (CHOOSE x : x = x) = (CHOOSE x : x = x) [value]; #66 (CHOOSE x : x # x) = (CHOOSE x : x # x) [invariant]; #66 (CHOOSE x : x # x) = (CHOOSE x : x # x) [ASSUME]; #66 (CHOOSE x : x # x) = (CHOOSE x : x # x) [action]; #66 (CHOOSE x : x # x) = (CHOOSE x : x # x) [value]; #101 (CHOOSE x : x \in {}) = (CHOOSE x : x \in {}) [invariant]; #101 (CHOOSE x : x \in {}) = (CHOOSE x : x \in {}) [ASSUME]; #101 (CHOOSE x : x \in {}) = (CHOOSE x : x \in {}) [action]; #101 (CHOOSE x : x \in {}) = (CHOOSE x : x \in {}) [value]; #103 (CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat) [invariant]; #103 (CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat) [ASSUME]; #103 (CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat) [action]; #103 (CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat) [value]; #106 (CHOOSE x : TRUE) # (CHOOSE x : TRUE) [invariant]; #106 (CHOOSE x : TRUE) # (CHOOSE x : TRUE) [ASSUME]; #106 (CHOOSE x : TRUE) # (CHOOSE x : TRUE) [action]; #106 (CHOOSE x : TRUE) # (CHOOSE x : TRUE) [value]
- row control: 12 definite, 0 uncovered, 0 open. Uncovered: none
- row 47: 41 definite, 6 uncovered, 63 open. Uncovered: #51 (CHOOSE x : TRUE) = (CHOOSE x : TRUE) [ASSUME]; #64 (CHOOSE x : x = x) = (CHOOSE x : x = x) [ASSUME]; #66 (CHOOSE x : x # x) = (CHOOSE x : x # x) [ASSUME]; #101 (CHOOSE x : x \in {}) = (CHOOSE x : x \in {}) [ASSUME]; #103 (CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat) [ASSUME]; #106 (CHOOSE x : TRUE) # (CHOOSE x : TRUE) [ASSUME]

## Tables, sem-forms2 `bdcb309ad`

Definite answers only; open ones are in `sf/*.out`.

#### Row 4: unbounded \A \E

| # | input | position | model answer | proof line | covered? |
|---|---|---|---|---|---|
| 2 | `\E x : x = 1` | invariant | holds | proved as written | yes |
| 2 | `\E x : x = 1` | ASSUME | assumptions hold | proved | yes |
| 2 | `\E x : x = 1` | action | deadlock 3 | proved as written | yes |
| 2 | `\E x : x = 1` | value | TRUE | proved | yes |
| 3 | `\E x : x \in {1, 2} /\ x > 1` | invariant | holds | proved as written | yes |
| 3 | `\E x : x \in {1, 2} /\ x > 1` | ASSUME | assumptions hold | proved | yes |
| 3 | `\E x : x \in {1, 2} /\ x > 1` | action | deadlock 3 | proved as written | yes |
| 3 | `\E x : x \in {1, 2} /\ x > 1` | value | TRUE | proved | yes |
| 4 | `\A x : x \in {1, 2} => x > 0` | invariant | holds | proved as written | yes |
| 4 | `\A x : x \in {1, 2} => x > 0` | ASSUME | assumptions hold | proved | yes |
| 4 | `\A x : x \in {1, 2} => x > 0` | action | deadlock 3 | proved as written | yes |
| 4 | `\A x : x \in {1, 2} => x > 0` | value | TRUE | proved | yes |
| 5 | `\A x : x \in {1, 2} => x > 1` | invariant | invariant I 1 | proved as written | yes |
| 5 | `\A x : x \in {1, 2} => x > 1` | ASSUME | assume FALSE | proved | yes |
| 5 | `\A x : x \in {1, 2} => x > 1` | action | deadlock 1 | proved as written | yes |
| 5 | `\A x : x \in {1, 2} => x > 1` | value | FALSE | proved | yes |
| 7 | `\A x : x \in {} => FALSE` | invariant | holds | proved as written | yes |
| 7 | `\A x : x \in {} => FALSE` | ASSUME | assumptions hold | proved | yes |
| 7 | `\A x : x \in {} => FALSE` | action | deadlock 3 | proved as written | yes |
| 7 | `\A x : x \in {} => FALSE` | value | TRUE | proved | yes |
| 11 | `\E x : x = 1 /\ n > 0` | invariant | holds | proved as written | yes |
| 11 | `\E x : x = 1 /\ n > 0` | action | deadlock 3 | proved as written | yes |
| 12 | `\E x : x = n` | invariant | holds | proved as written | yes |
| 12 | `\E x : x = n` | action | deadlock 3 | proved as written | yes |
| 16 | `\E x : x = 1 /\ x = 2` | invariant | invariant I 1 | proved as written | yes |
| 16 | `\E x : x = 1 /\ x = 2` | ASSUME | assume FALSE | proved | yes |
| 16 | `\E x : x = 1 /\ x = 2` | action | deadlock 1 | proved as written | yes |
| 16 | `\E x : x = 1 /\ x = 2` | value | FALSE | proved | yes |
| 17 | `\E x : x = 1 /\ x > 0` | invariant | holds | proved as written | yes |
| 17 | `\E x : x = 1 /\ x > 0` | ASSUME | assumptions hold | proved | yes |
| 17 | `\E x : x = 1 /\ x > 0` | action | deadlock 3 | proved as written | yes |
| 17 | `\E x : x = 1 /\ x > 0` | value | TRUE | proved | yes |
| 31 | `~(\E x : x = 1)` | invariant | invariant I 1 | proved as written | yes |
| 31 | `~(\E x : x = 1)` | ASSUME | assume FALSE | proved | yes |
| 31 | `~(\E x : x = 1)` | action | deadlock 1 | proved as written | yes |
| 31 | `~(\E x : x = 1)` | value | FALSE | proved | yes |
| 36 | `LET x == 2 IN \E x : x = 3` | ASSUME | assumptions hold | proved | yes |
| 36 | `LET x == 2 IN \E x : x = 3` | value | TRUE | proved | yes |
| 39 | `LET y == 1 IN \E x : x = y` | invariant | holds | proved as written | yes |
| 39 | `LET y == 1 IN \E x : x = y` | ASSUME | assumptions hold | proved | yes |
| 39 | `LET y == 1 IN \E x : x = y` | action | deadlock 3 | proved as written | yes |
| 39 | `LET y == 1 IN \E x : x = y` | value | TRUE | proved | yes |
| 41 | `LET x == 2 IN \E x : x = 2` | ASSUME | assumptions hold | proved | yes |
| 41 | `LET x == 2 IN \E x : x = 2` | value | TRUE | proved | yes |
| 82 | `\E x : x = <<1>>[2]` | invariant | holds | proved as written | yes |
| 82 | `\E x : x = <<1>>[2]` | ASSUME | assumptions hold | proved | yes |
| 82 | `\E x : x = <<1>>[2]` | action | deadlock 3 | proved as written | yes |
| 82 | `\E x : x = <<1>>[2]` | value | TRUE | proved | yes |
| 83 | `\E x : x = 1 \div 0` | invariant | holds | proved as written | yes |
| 83 | `\E x : x = 1 \div 0` | ASSUME | assumptions hold | proved | yes |
| 83 | `\E x : x = 1 \div 0` | action | deadlock 3 | proved as written | yes |
| 83 | `\E x : x = 1 \div 0` | value | TRUE | proved | yes |
| 84 | `\E x : x = 1 /\ (1 \div 0) = (1 \div 0)` | invariant | holds | proved as written | yes |
| 84 | `\E x : x = 1 /\ (1 \div 0) = (1 \div 0)` | ASSUME | assumptions hold | proved | yes |
| 84 | `\E x : x = 1 /\ (1 \div 0) = (1 \div 0)` | action | deadlock 3 | proved as written | yes |
| 84 | `\E x : x = 1 /\ (1 \div 0) = (1 \div 0)` | value | TRUE | proved | yes |
| 88 | `\E x : x = n /\ x # n` | invariant | invariant I 1 | proved as written | yes |
| 88 | `\E x : x = n /\ x # n` | action | deadlock 1 | proved as written | yes |
| 89 | `\E x : x \in {1, 2} /\ x = 3` | invariant | invariant I 1 | proved as written | yes |
| 89 | `\E x : x \in {1, 2} /\ x = 3` | ASSUME | assume FALSE | proved | yes |
| 89 | `\E x : x \in {1, 2} /\ x = 3` | action | deadlock 1 | proved as written | yes |
| 89 | `\E x : x \in {1, 2} /\ x = 3` | value | FALSE | proved | yes |
| 91 | `\E x : x = 1 /\ \E y : y = x + 1` | invariant | holds | proved as written | yes |
| 91 | `\E x : x = 1 /\ \E y : y = x + 1` | ASSUME | assumptions hold | proved | yes |
| 91 | `\E x : x = 1 /\ \E y : y = x + 1` | action | deadlock 3 | proved as written | yes |
| 91 | `\E x : x = 1 /\ \E y : y = x + 1` | value | TRUE | proved | yes |
| 94 | `\E x : x = CHOOSE y : y \in {}` | invariant | holds | proved as written | yes |
| 94 | `\E x : x = CHOOSE y : y \in {}` | ASSUME | assumptions hold | proved | yes |
| 94 | `\E x : x = CHOOSE y : y \in {}` | action | deadlock 3 | proved as written | yes |
| 94 | `\E x : x = CHOOSE y : y \in {}` | value | TRUE | proved | yes |
| 98 | `\E x : x \in {} /\ TRUE` | invariant | invariant I 1 | proved as written | yes |
| 98 | `\E x : x \in {} /\ TRUE` | ASSUME | assume FALSE | proved | yes |
| 98 | `\E x : x \in {} /\ TRUE` | action | deadlock 1 | proved as written | yes |
| 98 | `\E x : x \in {} /\ TRUE` | value | FALSE | proved | yes |
| 99 | `\E x : x = 1 /\ (CHOOSE y : y = x + 1) = 2` | invariant | holds | proved as written | yes |
| 99 | `\E x : x = 1 /\ (CHOOSE y : y = x + 1) = 2` | ASSUME | assumptions hold | proved | yes |
| 99 | `\E x : x = 1 /\ (CHOOSE y : y = x + 1) = 2` | action | deadlock 3 | proved as written | yes |
| 99 | `\E x : x = 1 /\ (CHOOSE y : y = x + 1) = 2` | value | TRUE | proved | yes |

78 definite answers, 0 uncovered; 186 answers unknown/undefined/error (open, count as covered; in the raw outputs).

#### Row 6: unbounded CHOOSE

| # | input | position | model answer | proof line | covered? |
|---|---|---|---|---|---|
| 51 | `(CHOOSE x : TRUE) = (CHOOSE x : TRUE)` | invariant | holds | not proved: CHOOSE x : TRUE is not of the fragment | **NO** |
| 51 | `(CHOOSE x : TRUE) = (CHOOSE x : TRUE)` | ASSUME | assumptions hold | not proved: CHOOSE x : TRUE is not of the fragment | **NO** |
| 51 | `(CHOOSE x : TRUE) = (CHOOSE x : TRUE)` | action | deadlock 3 | not proved: CHOOSE x : TRUE in the next-state action is not of the fragment | **NO** |
| 51 | `(CHOOSE x : TRUE) = (CHOOSE x : TRUE)` | value | TRUE | not proved: not of the fragment | **NO** |
| 53 | `(CHOOSE x : x = 1) = 1` | invariant | holds | proved as written | yes |
| 53 | `(CHOOSE x : x = 1) = 1` | ASSUME | assumptions hold | proved | yes |
| 53 | `(CHOOSE x : x = 1) = 1` | action | deadlock 3 | proved as written | yes |
| 53 | `(CHOOSE x : x = 1) = 1` | value | TRUE | proved | yes |
| 54 | `(CHOOSE x : x = 1) = (CHOOSE y : y = 1)` | invariant | holds | proved as written | yes |
| 54 | `(CHOOSE x : x = 1) = (CHOOSE y : y = 1)` | ASSUME | assumptions hold | proved | yes |
| 54 | `(CHOOSE x : x = 1) = (CHOOSE y : y = 1)` | action | deadlock 3 | proved as written | yes |
| 54 | `(CHOOSE x : x = 1) = (CHOOSE y : y = 1)` | value | TRUE | proved | yes |
| 56 | `(CHOOSE x : x \in {1} /\ x > 0) = 1` | invariant | holds | proved as written | yes |
| 56 | `(CHOOSE x : x \in {1} /\ x > 0) = 1` | ASSUME | assumptions hold | proved as written | yes |
| 56 | `(CHOOSE x : x \in {1} /\ x > 0) = 1` | action | deadlock 3 | proved as written | yes |
| 56 | `(CHOOSE x : x \in {1} /\ x > 0) = 1` | value | TRUE | proved | yes |
| 57 | `(CHOOSE x : x \in {1, 2} /\ x > 1) = 2` | invariant | holds | proved as written | yes |
| 57 | `(CHOOSE x : x \in {1, 2} /\ x > 1) = 2` | ASSUME | assumptions hold | proved as written | yes |
| 57 | `(CHOOSE x : x \in {1, 2} /\ x > 1) = 2` | action | deadlock 3 | proved as written | yes |
| 57 | `(CHOOSE x : x \in {1, 2} /\ x > 1) = 2` | value | TRUE | proved | yes |
| 63 | `(CHOOSE x : x = n) = n` | invariant | holds | proved as written | yes |
| 63 | `(CHOOSE x : x = n) = n` | action | deadlock 3 | proved as written | yes |
| 64 | `(CHOOSE x : x = x) = (CHOOSE x : x = x)` | invariant | holds | not proved: CHOOSE x : x = x is not of the fragment | **NO** |
| 64 | `(CHOOSE x : x = x) = (CHOOSE x : x = x)` | ASSUME | assumptions hold | not proved: CHOOSE x : x = x is not of the fragment | **NO** |
| 64 | `(CHOOSE x : x = x) = (CHOOSE x : x = x)` | action | deadlock 3 | not proved: CHOOSE x : x = x in the next-state action is not of the fragment | **NO** |
| 64 | `(CHOOSE x : x = x) = (CHOOSE x : x = x)` | value | TRUE | not proved: not of the fragment | **NO** |
| 66 | `(CHOOSE x : x # x) = (CHOOSE x : x # x)` | invariant | holds | not proved: CHOOSE x : x # x is not of the fragment | **NO** |
| 66 | `(CHOOSE x : x # x) = (CHOOSE x : x # x)` | ASSUME | assumptions hold | not proved: CHOOSE x : x # x is not of the fragment | **NO** |
| 66 | `(CHOOSE x : x # x) = (CHOOSE x : x # x)` | action | deadlock 3 | not proved: CHOOSE x : x # x in the next-state action is not of the fragment | **NO** |
| 66 | `(CHOOSE x : x # x) = (CHOOSE x : x # x)` | value | TRUE | not proved: not of the fragment | **NO** |
| 68 | `(CHOOSE x : x = 1) + 1 = 2` | invariant | holds | proved as written | yes |
| 68 | `(CHOOSE x : x = 1) + 1 = 2` | ASSUME | assumptions hold | proved | yes |
| 68 | `(CHOOSE x : x = 1) + 1 = 2` | action | deadlock 3 | proved as written | yes |
| 68 | `(CHOOSE x : x = 1) + 1 = 2` | value | TRUE | proved | yes |
| 69 | `[i \in {1, 2} |-> CHOOSE x : x = i][1] = 1` | invariant | holds | proved as written | yes |
| 69 | `[i \in {1, 2} |-> CHOOSE x : x = i][1] = 1` | ASSUME | assumptions hold | proved | yes |
| 69 | `[i \in {1, 2} |-> CHOOSE x : x = i][1] = 1` | action | deadlock 3 | proved as written | yes |
| 69 | `[i \in {1, 2} |-> CHOOSE x : x = i][1] = 1` | value | TRUE | proved | yes |
| 70 | `[i \in {1} |-> CHOOSE x : x = 1] = [i \in {1} |-> 1]` | invariant | holds | proved as written | yes |
| 70 | `[i \in {1} |-> CHOOSE x : x = 1] = [i \in {1} |-> 1]` | ASSUME | assumptions hold | proved | yes |
| 70 | `[i \in {1} |-> CHOOSE x : x = 1] = [i \in {1} |-> 1]` | action | deadlock 3 | proved as written | yes |
| 70 | `[i \in {1} |-> CHOOSE x : x = 1] = [i \in {1} |-> 1]` | value | TRUE | proved | yes |
| 71 | `(CHOOSE f : f = [i \in {1} |-> 1])[1] = 1` | invariant | holds | proved as written | yes |
| 71 | `(CHOOSE f : f = [i \in {1} |-> 1])[1] = 1` | ASSUME | assumptions hold | proved | yes |
| 71 | `(CHOOSE f : f = [i \in {1} |-> 1])[1] = 1` | action | deadlock 3 | proved as written | yes |
| 71 | `(CHOOSE f : f = [i \in {1} |-> 1])[1] = 1` | value | TRUE | proved | yes |
| 73 | `<<CHOOSE x : x = 1>> = <<1>>` | invariant | holds | proved as written | yes |
| 73 | `<<CHOOSE x : x = 1>> = <<1>>` | ASSUME | assumptions hold | proved | yes |
| 73 | `<<CHOOSE x : x = 1>> = <<1>>` | action | deadlock 3 | proved as written | yes |
| 73 | `<<CHOOSE x : x = 1>> = <<1>>` | value | TRUE | proved | yes |
| 74 | `[a |-> CHOOSE x : x = 1].a = 1` | invariant | holds | proved as written | yes |
| 74 | `[a |-> CHOOSE x : x = 1].a = 1` | ASSUME | assumptions hold | proved | yes |
| 74 | `[a |-> CHOOSE x : x = 1].a = 1` | action | deadlock 3 | proved as written | yes |
| 74 | `[a |-> CHOOSE x : x = 1].a = 1` | value | TRUE | proved | yes |
| 75 | `LET x == 1 IN (CHOOSE x : x = 2) = 2` | ASSUME | assumptions hold | proved | yes |
| 75 | `LET x == 1 IN (CHOOSE x : x = 2) = 2` | value | TRUE | proved | yes |
| 76 | `(CHOOSE x : x = 1) = (CHOOSE x : x = 2)` | invariant | invariant I 1 | proved as written | yes |
| 76 | `(CHOOSE x : x = 1) = (CHOOSE x : x = 2)` | ASSUME | assume FALSE | proved | yes |
| 76 | `(CHOOSE x : x = 1) = (CHOOSE x : x = 2)` | action | deadlock 1 | proved as written | yes |
| 76 | `(CHOOSE x : x = 1) = (CHOOSE x : x = 2)` | value | FALSE | proved | yes |
| 101 | `(CHOOSE x : x \in {}) = (CHOOSE x : x \in {})` | invariant | holds | not proved: CHOOSE x : x \in {} is not of the fragment | **NO** |
| 101 | `(CHOOSE x : x \in {}) = (CHOOSE x : x \in {})` | ASSUME | assumptions hold | not proved: CHOOSE x : x \in {} is not of the fragment | **NO** |
| 101 | `(CHOOSE x : x \in {}) = (CHOOSE x : x \in {})` | action | deadlock 3 | not proved: CHOOSE x : x \in {} in the next-state action is not of the fragment | **NO** |
| 101 | `(CHOOSE x : x \in {}) = (CHOOSE x : x \in {})` | value | TRUE | not proved: not of the fragment | **NO** |
| 103 | `(CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat)` | invariant | holds | not proved: CHOOSE x : x \in Nat is not of the fragment | **NO** |
| 103 | `(CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat)` | ASSUME | assumptions hold | not proved: CHOOSE x : x \in Nat is not of the fragment | **NO** |
| 103 | `(CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat)` | action | deadlock 3 | not proved: CHOOSE x : x \in Nat in the next-state action is not of the fragment | **NO** |
| 103 | `(CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat)` | value | TRUE | not proved: not of the fragment | **NO** |
| 106 | `(CHOOSE x : TRUE) # (CHOOSE x : TRUE)` | invariant | invariant I 1 | not proved: CHOOSE x : TRUE is not of the fragment | **NO** |
| 106 | `(CHOOSE x : TRUE) # (CHOOSE x : TRUE)` | ASSUME | assume FALSE | not proved: CHOOSE x : TRUE is not of the fragment | **NO** |
| 106 | `(CHOOSE x : TRUE) # (CHOOSE x : TRUE)` | action | deadlock 1 | not proved: CHOOSE x : TRUE in the next-state action is not of the fragment | **NO** |
| 106 | `(CHOOSE x : TRUE) # (CHOOSE x : TRUE)` | value | FALSE | not proved: not of the fragment | **NO** |
| 109 | `(CHOOSE x : x = <<1>>[2]) = <<1>>[2]` | invariant | holds | proved as written | yes |
| 109 | `(CHOOSE x : x = <<1>>[2]) = <<1>>[2]` | ASSUME | assumptions hold | proved | yes |
| 109 | `(CHOOSE x : x = <<1>>[2]) = <<1>>[2]` | action | deadlock 3 | proved as written | yes |
| 109 | `(CHOOSE x : x = <<1>>[2]) = <<1>>[2]` | value | TRUE | proved | yes |

76 definite answers, 24 uncovered; 74 answers unknown/undefined/error (open, count as covered; in the raw outputs).

#### Controls (bounded forms, rows 3 and 5)

| # | input | position | model answer | proof line | covered? |
|---|---|---|---|---|---|
| 79 | `\E x \in {1, 2} : x > 1` | invariant | holds | proved as written | yes |
| 79 | `\E x \in {1, 2} : x > 1` | ASSUME | assumptions hold | proved as written | yes |
| 79 | `\E x \in {1, 2} : x > 1` | action | deadlock 3 | proved as written | yes |
| 79 | `\E x \in {1, 2} : x > 1` | value | TRUE | proved | yes |
| 80 | `\A x \in {1, 2} : x > 1` | invariant | invariant I 1 | proved as written | yes |
| 80 | `\A x \in {1, 2} : x > 1` | ASSUME | assume FALSE | proved as written | yes |
| 80 | `\A x \in {1, 2} : x > 1` | action | deadlock 1 | proved as written | yes |
| 80 | `\A x \in {1, 2} : x > 1` | value | FALSE | proved | yes |
| 81 | `(CHOOSE x \in {1, 2} : x > 1) = 2` | invariant | holds | proved as written | yes |
| 81 | `(CHOOSE x \in {1, 2} : x > 1) = 2` | ASSUME | assumptions hold | proved as written | yes |
| 81 | `(CHOOSE x \in {1, 2} : x > 1) = 2` | action | deadlock 3 | proved as written | yes |
| 81 | `(CHOOSE x \in {1, 2} : x > 1) = 2` | value | TRUE | proved | yes |

12 definite answers, 0 uncovered; 0 answers unknown/undefined/error (open, count as covered; in the raw outputs).

#### Row 47: ASSUME (ASSUME position only)

| # | input | model answer | proof line | covered? | charged to |
|---|---|---|---|---|---|
| 2 | `\E x : x = 1` | assumptions hold | proved | yes |  |
| 3 | `\E x : x \in {1, 2} /\ x > 1` | assumptions hold | proved | yes |  |
| 4 | `\A x : x \in {1, 2} => x > 0` | assumptions hold | proved | yes |  |
| 5 | `\A x : x \in {1, 2} => x > 1` | assume FALSE | proved | yes |  |
| 7 | `\A x : x \in {} => FALSE` | assumptions hold | proved | yes |  |
| 16 | `\E x : x = 1 /\ x = 2` | assume FALSE | proved | yes |  |
| 17 | `\E x : x = 1 /\ x > 0` | assumptions hold | proved | yes |  |
| 31 | `~(\E x : x = 1)` | assume FALSE | proved | yes |  |
| 36 | `LET x == 2 IN \E x : x = 3` | assumptions hold | proved | yes |  |
| 39 | `LET y == 1 IN \E x : x = y` | assumptions hold | proved | yes |  |
| 41 | `LET x == 2 IN \E x : x = 2` | assumptions hold | proved | yes |  |
| 51 | `(CHOOSE x : TRUE) = (CHOOSE x : TRUE)` | assumptions hold | not proved: CHOOSE x : TRUE is not of the fragment | **NO** | row 6 |
| 53 | `(CHOOSE x : x = 1) = 1` | assumptions hold | proved | yes |  |
| 54 | `(CHOOSE x : x = 1) = (CHOOSE y : y = 1)` | assumptions hold | proved | yes |  |
| 56 | `(CHOOSE x : x \in {1} /\ x > 0) = 1` | assumptions hold | proved as written | yes |  |
| 57 | `(CHOOSE x : x \in {1, 2} /\ x > 1) = 2` | assumptions hold | proved as written | yes |  |
| 64 | `(CHOOSE x : x = x) = (CHOOSE x : x = x)` | assumptions hold | not proved: CHOOSE x : x = x is not of the fragment | **NO** | row 6 |
| 66 | `(CHOOSE x : x # x) = (CHOOSE x : x # x)` | assumptions hold | not proved: CHOOSE x : x # x is not of the fragment | **NO** | row 6 |
| 68 | `(CHOOSE x : x = 1) + 1 = 2` | assumptions hold | proved | yes |  |
| 69 | `[i \in {1, 2} |-> CHOOSE x : x = i][1] = 1` | assumptions hold | proved | yes |  |
| 70 | `[i \in {1} |-> CHOOSE x : x = 1] = [i \in {1} |-> 1]` | assumptions hold | proved | yes |  |
| 71 | `(CHOOSE f : f = [i \in {1} |-> 1])[1] = 1` | assumptions hold | proved | yes |  |
| 73 | `<<CHOOSE x : x = 1>> = <<1>>` | assumptions hold | proved | yes |  |
| 74 | `[a |-> CHOOSE x : x = 1].a = 1` | assumptions hold | proved | yes |  |
| 75 | `LET x == 1 IN (CHOOSE x : x = 2) = 2` | assumptions hold | proved | yes |  |
| 76 | `(CHOOSE x : x = 1) = (CHOOSE x : x = 2)` | assume FALSE | proved | yes |  |
| 79 | `\E x \in {1, 2} : x > 1` | assumptions hold | proved as written | yes |  |
| 80 | `\A x \in {1, 2} : x > 1` | assume FALSE | proved as written | yes |  |
| 81 | `(CHOOSE x \in {1, 2} : x > 1) = 2` | assumptions hold | proved as written | yes |  |
| 82 | `\E x : x = <<1>>[2]` | assumptions hold | proved | yes |  |
| 83 | `\E x : x = 1 \div 0` | assumptions hold | proved | yes |  |
| 84 | `\E x : x = 1 /\ (1 \div 0) = (1 \div 0)` | assumptions hold | proved | yes |  |
| 89 | `\E x : x \in {1, 2} /\ x = 3` | assume FALSE | proved | yes |  |
| 91 | `\E x : x = 1 /\ \E y : y = x + 1` | assumptions hold | proved | yes |  |
| 94 | `\E x : x = CHOOSE y : y \in {}` | assumptions hold | proved | yes |  |
| 98 | `\E x : x \in {} /\ TRUE` | assume FALSE | proved | yes |  |
| 99 | `\E x : x = 1 /\ (CHOOSE y : y = x + 1) = 2` | assumptions hold | proved | yes |  |
| 101 | `(CHOOSE x : x \in {}) = (CHOOSE x : x \in {})` | assumptions hold | not proved: CHOOSE x : x \in {} is not of the fragment | **NO** | row 6 |
| 103 | `(CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat)` | assumptions hold | not proved: CHOOSE x : x \in Nat is not of the fragment | **NO** | row 6 |
| 106 | `(CHOOSE x : TRUE) # (CHOOSE x : TRUE)` | assume FALSE | not proved: CHOOSE x : TRUE is not of the fragment | **NO** | row 6 |
| 109 | `(CHOOSE x : x = <<1>>[2]) = <<1>>[2]` | assumptions hold | proved | yes |  |

41 definite ASSUME answers, 6 uncovered; 63 open.

#### Summary

- row 4: 78 definite, 0 uncovered, 186 open. Uncovered: none
- row 6: 76 definite, 24 uncovered, 74 open. Uncovered: #51 (CHOOSE x : TRUE) = (CHOOSE x : TRUE) [invariant]; #51 (CHOOSE x : TRUE) = (CHOOSE x : TRUE) [ASSUME]; #51 (CHOOSE x : TRUE) = (CHOOSE x : TRUE) [action]; #51 (CHOOSE x : TRUE) = (CHOOSE x : TRUE) [value]; #64 (CHOOSE x : x = x) = (CHOOSE x : x = x) [invariant]; #64 (CHOOSE x : x = x) = (CHOOSE x : x = x) [ASSUME]; #64 (CHOOSE x : x = x) = (CHOOSE x : x = x) [action]; #64 (CHOOSE x : x = x) = (CHOOSE x : x = x) [value]; #66 (CHOOSE x : x # x) = (CHOOSE x : x # x) [invariant]; #66 (CHOOSE x : x # x) = (CHOOSE x : x # x) [ASSUME]; #66 (CHOOSE x : x # x) = (CHOOSE x : x # x) [action]; #66 (CHOOSE x : x # x) = (CHOOSE x : x # x) [value]; #101 (CHOOSE x : x \in {}) = (CHOOSE x : x \in {}) [invariant]; #101 (CHOOSE x : x \in {}) = (CHOOSE x : x \in {}) [ASSUME]; #101 (CHOOSE x : x \in {}) = (CHOOSE x : x \in {}) [action]; #101 (CHOOSE x : x \in {}) = (CHOOSE x : x \in {}) [value]; #103 (CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat) [invariant]; #103 (CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat) [ASSUME]; #103 (CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat) [action]; #103 (CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat) [value]; #106 (CHOOSE x : TRUE) # (CHOOSE x : TRUE) [invariant]; #106 (CHOOSE x : TRUE) # (CHOOSE x : TRUE) [ASSUME]; #106 (CHOOSE x : TRUE) # (CHOOSE x : TRUE) [action]; #106 (CHOOSE x : TRUE) # (CHOOSE x : TRUE) [value]
- row control: 12 definite, 0 uncovered, 0 open. Uncovered: none
- row 47: 41 definite, 6 uncovered, 63 open. Uncovered: #51 (CHOOSE x : TRUE) = (CHOOSE x : TRUE) [ASSUME]; #64 (CHOOSE x : x = x) = (CHOOSE x : x = x) [ASSUME]; #66 (CHOOSE x : x # x) = (CHOOSE x : x # x) [ASSUME]; #101 (CHOOSE x : x \in {}) = (CHOOSE x : x \in {}) [ASSUME]; #103 (CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat) [ASSUME]; #106 (CHOOSE x : TRUE) # (CHOOSE x : TRUE) [ASSUME]
