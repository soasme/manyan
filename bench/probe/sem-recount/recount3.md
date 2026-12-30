# Recount 3: manyan-sem proofs against TLA+ (52 constructs)

A measurement run. No source changed. Same 52 rows, convention and citation format as `recount2.md` (`origin/probe/sem-recount-2`, 061c4decf).

- **Head counted:** `origin/lean-fast` = `39a30dfc5` (#1008). 9 commits after recount 2's `6cdc046d2` that touch answers or proofs: #1166, #1523 (cfg substitution, row 46), #1533 (ENABLED's oracle, groundwork), #1537 and #1567 (a claim's kinds, #1515), #1560 (Nat/Int/STRING as an operator's set argument, rows 43, 28), #1615 (`tla.wallSecs`, no answer), #1008 (instance WF_/SF_, row 49), #700.
- Lean 4.34.0 from GitHub (elan-init.sh from raw.githubusercontent.com, `elan toolchain link`). 15 GB RAM, 4 cores.
- `lake build Manyanlib.Ref.Audit Manyanlib manyan-sem`: **exit 0** (244 jobs, 5m54s). Every `#assert_axioms` in `Ref/Audit.lean` holds. Not run here: `leanchecker`, `make test-sem` as a suite (the `exprs.proofs.out` golden was diffed and is identical; `proofs.out` was read, not diffed).
- Citations: `name (File:line, Audit:N)`; lines at this head. `E:n` = line n of `tests/ref/exprs`; `P:n` = header line of the module in `tests/ref/proofs.out`; `X.txt:n` = line n of a probe file in this directory (outputs of probes are quoted in the cells, as `proofs.out` lines would read).
- **Convention** (unchanged): a definite answer (a value, TRUE/FALSE, holds/violated) that `manyan-sem proof` does not prove is charged to the construct that takes it outside the fragment; `unknown`/`undefined` answers are open and count as covered. "proved" and "proved as written" both count as proved. An answer that is a set not enumerated (`Nat`) counts as open.

## Totals

| | full | partial | open-only | none |
|---|---|---|---|---|
| gap list (a3f9b4cff) | 20 (38%) | 26 (50%) | 3 (6%) | 3 (6%) |
| recount 1, `669c8e69c` | 23 (44.2%) | 23 (44.2%) | 5 (9.6%) | 1 (1.9%) |
| recount 2, `6cdc046d2` | 30 (57.7%) | 16 (30.8%) | 5 (9.6%) | 1 (1.9%) |
| **recount 3, `39a30dfc5`** | **30 (57.7%)** | **16 (30.8%)** | **5 (9.6%)** | **1 (1.9%)** |

No row changed status. Rows 43, 28, 46 and 49 each moved forward but not over (below); no row moved down.

- **full (30):** 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 14, 18, 20, 22, 24, 25, 26, 27, 29, 30, 31, 32, 35, 36, 37, 38, 39, 48, 50, 51.
- **partial (16):** 13, 15, 16, 17, 19, 21, 23, 28, 33, 40, 43, 44, 45, 46, 47, 49.
- **open-only (5):** 4, 6, 34, 41, 42.
- **none (1):** 52.

## Partial rows: the smallest uncovered, definite input

"Model" is what `manyan-sem model` answers; "proof" is the first line of `manyan-sem proof` (or `-values`). Every input here has a definite model answer. Probe modules are the ones `runinv.sh` and `modassume.sh` build (one module per probe; `EXTENDS Integers, Sequences, FiniteSets`, `VARIABLE n`, `Init == n = 1`, `Next == n < 3 /\ n' = n + 1`, the input as invariant `I`) unless a golden is named.

| # | row | smallest uncovered input | model | proof line |
|---|---|---|---|---|
| 13 | SUBSET | `CASE 1 = 1 -> SUBSET {1} [] OTHER -> {}` (exprs3.txt:47) | `{{}, {1}}` | `not proved: not of the fragment` |
|  |  | also `[<<SUBSET {1}>> EXCEPT ![1] = {}]` (exprs3.txt:38), `LET Ap(Op(_), a) == Op(a) IN Ap(SUBSET, {1})` (exprs2.txt:62; E:59 has it with `F(SUBSET)`); with a state variable `{SUBSET {n}} = {{{}, {n}}}` (setforms.txt:19) | holds | `invariant I not proved: {SUBSET {n}} is not of the fragment` |
|  |  | goldens `FragPartFun` P:988 (`OutsideSeq`, `OutsideDomain`), `FragPartCap` P:1002 (`OutsideCapFun`) | OutsideSeq violated | `invariant OutsideSeq not proved: <<SUBSET {n}>> is not of the fragment` (P:1000) |
| 15 | f[x], DOMAIN | `[i \in Nat |-> [j \in Nat |-> i + j]][1][2]` (exprs2.txt:32) | `3` | `not proved: not of the fragment` |
|  |  | with a state variable `<<[i \in Nat |-> i]>>[1][n] = n` (setforms.txt:69), `[a |-> [i \in Nat |-> i]].a[n] = n` (:70), `LET F == [i \in Nat |-> [j \in Nat |-> i + j]] IN F[n][1] = n + 1` (:63) | holds | `invariant I not proved: [i \in Nat |-> i] is not of the fragment`. (The unlet form `[i \in Nat |-> [j \in Nat |-> i + j]][n][1] = n + 1`, :64, is proved.) Goldens `FragUnion` P:808, `FragMapApp` P:832, `FragTupleApp` P:838, `FragRecApp` P:844, `FragPartLazy` P:959 (`OutsideApart`, P:972). |
| 16 | [x \in S \|-> e] | `[[x \in {1,2} |-> {x} \X {1}] EXCEPT ![1] = {}]` (exprs3.txt:41) | `<<{}, {<<2, 1>>}>>` | `not proved: not of the fragment`. Also `[[x \in {1,2} |-> SUBSET {x}] EXCEPT ![1] = {}]` (:40), and the nested/in-tuple forms of row 15. |
| 17 | [S -> T] | `[[a |-> [{1} -> {2}]] EXCEPT !.a = {}]` (exprs3.txt:36) | `[a |-> {}]` | `not proved: not of the fragment` |
|  |  | with a state variable `{[{1} -> {n}]} = {{<<n>>}}` (setforms2.txt:25), `LET S(k) == [{1} -> {k}] IN S(n) = {<<n>>}` (:6), `<<SUBSET {n}>> \notin [Nat -> SUBSET {n}]` (setforms.txt:43) | holds | `invariant I not proved: {[{1} -> {n}]} is not of the fragment` |
| 19 | recursive function | `fib[n \in Nat] == IF n < 2 THEN n ELSE fib[n-1] + fib[n-2]` with `ASSUME fib = fib` (`modassume.sh`) | assumptions hold | `not proved: the definition fib, of a part is not of the fragment` |
|  |  | golden `MutualFcn` P:1038 (`fact1[n] == fact[n]` defined before `fact`; `Inv` holds) | holds (deadlock 5) | `not proved: fact1, which mentions fact defined after it is not of the fragment` (P:1039) |
| 21 | record sets | `[[a |-> [b : {1}]] EXCEPT !.a = {}]` (exprs3.txt:37) | `[a |-> {}]` | `not proved: not of the fragment` |
|  |  | with a state variable `{[a : {n}]} = {{[a |-> n]}}` (setforms2.txt:24), `LET S(k) == [a : {k}] IN S(n) = {[a |-> n]}` (:5), `LET Id(S) == S IN Id([a : {n}]) = {[a |-> n]}` (:15) | holds | `invariant I not proved: {[a : {n}]} is not of the fragment` |
| 23 | \X | `{{1} \X {2}} = {{<<1, 2>>}}` (exprs3.txt:25) | `TRUE` | `not proved: not of the fragment` |
|  |  | `[<<{1} \X {2}>> EXCEPT ![1] = {}]` (exprs3.txt:35); with a state variable `LET P(S) == S \X {2} IN P({n}) = {<<n, 2>>}` (setforms3.txt:15), `LET F(S) == S IN F({1} \X {n}) = {<<1, n>>}` (setforms4.txt:15), `{{x} \X {1} : x \in {n, 2}} # {}` (setforms2.txt:30) | holds | `invariant I not proved: ... is not of the fragment` |
| 28 | LET | `ASSUME F(Nat)` after `F(S) == 3 \in S` *unnamed*: see row 43. Same-name LETs of different kinds: golden `KindsScopeSame` P:1051, `A == (LET F(a) == a IN n = 1) /\ (LET F(S) == 1 IN F({1} \X {2}) = 1)` | holds | `invariant A not proved: LET F(a) == a IN n = 1 is not of the fragment` (P:1052). Smaller: `(LET F(a) == a IN n = 1) /\ (LET F(S) == 1 IN F(Nat) = 1)` (kinds.txt:3): model `invariant I 2`, proof `invariant I not proved: LET F(a) == a IN n = 1 is not of the fragment`. Also `KindsScopeReach` P:1055 (the second LET reached through a definition `D`), `KindsScopeClaims` P:1057 (`B`: `F({1} \X {2}) is not of the fragment`). |
| 33 | ENABLED | golden `PrimedEnabled` P:119: `A == x < 2 /\ x' = x + 1`, `Next == x' = x + 1 /\ (ENABLED A)'` | deadlock 2 | `not proved: ENABLED A in the next-state action is not of the fragment` (P:120) |
|  |  | `InstEnabled` P:297 (`E == I!E`, `EU`, `EA`, `Nested`, `Try`, `EP`, `ES`: model `Direct` violated at 1, `Fair` violated), `InstEnabledAtom` P:785 (`Both` holds, `NotE` violated, `Impl`, `Iff` hold), `BookInstance` P:309 (13 invariants, 13 `Always*` properties, all hold); `Primed` P:70, `Forms` P:72 (`ENABLED A` in the next-state action) | as listed | `invariant E not proved: I!E is not of the fragment` (P:298), `property Both not proved: I!E is not of the fragment` (P:787), `invariant BookG not proved: I!G(x, FALSE) is not of the fragment` (P:310) |
| 40 | -+-> | W2.tla Q11: `(Init /\ [][Next]_x) -+-> (CASE x = 0 -> []TRUE [] OTHER -> []TRUE)` | `property Q11 holds` | `property Q11 not proved: the temporal operator -+->` |
|  |  | The other W2 properties and `OpenArrow` P:701, `OpenHolds` P:735, `OpenConstraint` P:741 answer `unknown` (open). | | |
| 43 | operator definition | `F(S) == 3 \in S` and the unnamed `ASSUME F(Nat)` (`EXTENDS Integers`) | assumptions hold | `assumption 1 not proved: 3 \in S is not of the fragment` |
|  |  | The same assumption *named* (`ASSUME FNat == F(Nat)`) is `proved as written` (golden `SetArgs` P:1064); so is `F(Nat)` as an invariant (with or without a state variable, `F(Int)`, `F(Nat \ {n})` violated at 3, `F({n, 3})`) and `LET F(S) == 3 \in S IN F(Nat)` as a value (E:212). Not proved when unnamed: `ASSUME F(Nat)`, `ASSUME F(Int)`, `ASSUME F(Nat) /\ TRUE`, `ASSUME F(Nat \cup {1})`, `ASSUME LET F(S) == 3 \in S IN F(Nat)` (`F(Nat) is not of the fragment`), `F({x \in Nat : x > 2})`. `ASSUME F({1,3})` unnamed is proved. | | |
| 44 | higher-order | `Ap(Op(_), v) == Op(v)`, `RECURSIVE g(_)`, `g(k) == IF k = 0 THEN 1 ELSE 2 * g(k - 1)`, `ASSUME Q == Ap(g, 3) = 8` (the module-level form of `LetRecursive` 4) | assumptions hold | `assumption 1 not proved: Op(v) is not of the fragment`. Same with `g` a `LET RECURSIVE`: `LetRecursive` P:231, `assumption 4 not proved: Op(v) is not of the fragment` (P:235). |
|  |  | E:59 (`F(SUBSET)`, see row 13); E:63-67 (`Permutations`, `SortSeq(<<3,1,2>>, <)` = `<<1, 2, 3>>`, library operators, charged here only) | definite | `not proved: not of the fragment` |
| 45 | RECURSIVE | the row 44 module (a recursive operator as an argument); `RecursiveUnfixedNot` P:1032 (`R` not monotone; `ASSUME 3 \in R(0)`) | `assume FALSE` | `assumption 1 not proved: R(n + 1) is not of the fragment` (P:1033); `MutualFcn` P:1038 as row 19. `RecLocal` P:804, `RecLocalInst` P:806 answer `unknown: the operator Sum` (open). |
| 46 | CONSTANT/VARIABLE + cfg | `OpConst` P:124 (`-. a == a + 100`, cfg `... <- ...`; `Inv == x = <<4, 3, 101, 2>>`) | holds | `not proved: the override of -. is not of the fragment` (P:125). `Forms` P:72 `localstd/LocalStd`: `not proved: the override of IsFiniteSet is not of the fragment` (P:85); `Forms` `Inv`: `h is not of the fragment` (P:73). |
| 47 | ASSUME | the row 43 input; `LetRecursive` 4 (P:235); `RecursiveUnfixedNot` (P:1033) | as above | as above. `UnansweredAssume` P:801, `LocalInstHidden` P:445, `InstLocalHidden` P:763, `InstLocalNestHidden` P:769: model `unknown` (open). |
| 49 | INSTANCE | `InstEnabled` P:297 `E == I!E`, as row 33 (the `ENABLED` reading). New: `InstFair`, `InstFairBad` (tests/prove, by #1008's message; `check.sh` not run here) read an instance's WF_/SF_ as written; no `proofs.out` line. | holds / violated | `invariant E not proved: I!E is not of the fragment` |

kinds.txt, for row 28, is five lines (each run through `runinv.sh`): the one above, `(LET F(a) == a IN F(n) = 1) /\ (LET F(S) == S IN F({1}) = {1})` (proved as written), `(LET F(a) == a + 1 IN F(n) = 2) /\ (LET F(S) == 1 IN F({1} \X {2}) = 1)` (not proved), `(LET F(a) == a IN n = 1) /\ (LET F(S) == 3 \in S IN F(Nat))` (not proved), `(LET F(a) == a IN n = 1) /\ (LET F(S) == 3 \in S IN F({3}))` (proved).

## Rows that moved under their status

| # | before (6cdc046d2) | now | citation |
|---|---|---|---|
| 43, 28 | `F(Nat)`, `F(Int)`, `F(Nat \ {5})`, `LET N == Nat IN F(N)`, `G(Nat)` with `G(T) == F(T)`: not proved as assumptions, and `LET F(S) == 3 \in S IN F(Nat)` value | proved when the assumption is named or the claim is an invariant; value proved (E:212, E:213 `3 \in Id(Nat)`); unnamed assumptions still not | #1560: `argsKind?_get` (Decide:448, Audit:560), `EnvRep.zipCall` (Fragment:2064, Audit:560); goldens `SetArgs` P:1064, `SetArgsBad` P:1071 (proved as FALSE, matching the model `assume FALSE`), E:212-215. E:214 `LET Id(S) == S IN Id(Nat)` stays not proved (value `Nat`, open by convention). |
| 46 | `SubstConst`, `OverrideIn`, `CfgReplaceInstance`, `CfgReplaceNamed`: not of the fragment | proved | #1523 (`substsAsDefs`, Check:115). `OpConst` stays not proved (the `-.` override). |
| 33 | `PrimedEnabled`, `InstEnabled*`, `BookInstance` | unchanged | #1533 is groundwork (`enabled_rep`, `enabled_oracle_rep`, EnabledRep:78, 128, Audit:271); no golden line changed. |
| 49 | `Fair`-style instance with WF_/SF_ | `InstFair` pinned in tests/prove (not run here) | #1008: `den_tw` (TwinDen:81, Audit:443), `twinReads?_flatOf` (FlatCheck:625, Audit:444). |
| 28 | n/a | new uncovered: same-name LETs of different kinds | #1515 parts 1-2 (#1537, #1567): `fragmentOf?_sound` (Decide:2240, Audit:330). `KindsScopeSame` P:1051, `KindsScopeReach` P:1055, `KindsScopeClaims` P:1057 are pinned as not proved (one theta per module). |

## Rows with the same status

| # | status | note |
|---|---|---|
| 1-3, 5, 7-9, 12, 18, 20, 22, 24-27 | full | every `exprs` line not "proved" is `unknown`/`undefined`, except E:59, E:63-67, E:187, E:214 (rows 13, 44, 43). `exprs.proofs.out` regenerates identical. Rows 18, 20, 22 stay full by the charging convention (their uncovered forms are charged to 13, 15-17, 21, 23): `[[a |-> {1} \X {2}] EXCEPT !.a = {}]` (exprs3.txt:34) is still not proved. |
| 10, 11, 14 | full | exprs2.txt/setforms*.txt: no `\cup`/`\cap`/`\`, filter or `UNION` form fails alone. Filter under a parameterized LET over a state variable (`LET S(k) == {s \in SUBSET {1, 2} : k \in s} IN S(n) # {}`, setforms2.txt:9, model `invariant I 3`) fails only through `SUBSET` inside a LET (rows 13, 28). |
| 29-32 | full | probe Act.tla: 11 lines, all proved. |
| 35-39 | full | probe T1.tla (and `T1s.cfg`): 24 of 24 proved; T2.tla: 21 of 22 proved, Q8's model is `unknown: a temporal formula where a value is needed` (open). `Live` P:7, `Fair` P:10, `Weak` P:32, `Strong` P:35. Theorems as recount 2 (`law_tbox` Laws:447, `law_tdiamond` :452, `law_tleadsto` :468, `law_twf` :478, `law_tsf` :499, `law_tsf_wf` :510, Audit:386-388; `box_sat`, `leadsTo_sat`, `wf_sat`, `sf_sat` Liveness:169-207, Audit:403; `ev_sat` ProveFlat:436, Audit:415; `model_property_holds_tsem` TemporalRun:3414, Audit:295, `..._violated_tsem` :3483, `..._holds_spec` :3447, Audit:297, `..._violated_spec` :3522, Audit:298). `CaseProp` `Two`/`None`, `CaseAgree` `Differ`: model `unknown` (open); `CaseClash`, `CaseGap`, `CaseOp`: open. |
| 48, 50, 51 | full | goldens as before; `LocalInstHidden`, `InstLocalHidden`, `InstLocalNestHidden`: model `unknown: the operator L!Twice` / `I!Helper` (open). Least certain rows, as before. |
| 4, 6 | open-only | unchanged. |
| 34, 41, 42 | open-only | Hid.tla: `property P unknown: the operator \EE`; proof `[] (h \in {0, 1}) is not of the fragment`. `ActCdot` P:783: model `unknown: a state that leaves x with no value` (open). |
| 52 | none | no theorem line. |

## Limits

- Sample, not proof: all 215 `exprs` lines, every "not proved" line of `proofs.out` (88) sorted by the model's answer (definite or `unknown`), and the 353 probe inputs of recount 2 rerun at this head (exprs2-4, setforms1-4, letop, T1, T1s, T2, W2, Act, Hid; one module per probe via `runinv.sh`) plus about 30 new modules for rows 19, 28, 43-45. A "full" row means no uncovered definite answer found.
- The unnamed-vs-named `ASSUME` split of row 43 is a probe finding, not a golden: `SetArgs` names its assumptions. Why the unnamed ones stay outside is not investigated (the claim's kinds, #1515, is the nearest suspect).
- Not measured: `leanchecker`, `make test-sem` as a whole, TLC comparison, `make mutants-sem`.
- The probe scripts' `S=` path points at this machine's `.lake/build/bin/manyan-sem`.
