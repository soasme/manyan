# Specular: what it found in Manyan

[Specular](https://github.com/specular-org/Specular) reads Manyan's code with an AI agent, writes TLA⁺ models of the parts that carry state, checks the models with Manyan, and tries to reproduce what the models find. This page lists every bug it has found in Manyan, so that nobody has to piece the history together from issues and commits. For how to run it, see "Specular analysis" in `AGENTS.md`. For what the agent is told, see `docs/specular-guidance.md` (the distributed search), `docs/specular-guidance-semantics.md` (what a specification means) and `docs/specular-guidance-features.md` (the features of 0.33 to 0.35) and `docs/specular-guidance-changes.md` (what changed for 0.36.0).

A finding is a lead until someone reproduces it. A row below is a finding that was reproduced by hand with Manyan, and, where TLC or manyan-sem is the oracle, with it too. The last section lists what was not.

## Scans

| Scan | Date | Manyan | What it looked at | Models | Cost |
|---|---|---|---|---|---|
| 1 | 2026-12-17 | 0.29.3 | Workers, `-coordinator`, `-join`, `-metadir`, checkpoints, `-jit`, liveness with workers | `.specular/specs/distributed-0.29.3/` | about $170, 9 hours |
| 2 | 2026-12-21 | 0.32.3 | What a specification means: parser, levels, evaluator, modules, configuration, liveness, `-strict` | `.specular/specs/semantics-0.32.3/` | about $142, 13.5 hours |
| 3 | 2026-12-24 | next-0.36 at 1567f70a | tlasm, `-backend`, the IR, `-vacuity`, `-strict` temporal forms, workers and checkpoints after 0.32.3, liveness under VIEW and SYMMETRY | `.specular/specs/features-0.35.0/` | about $51, 5 hours |
| 4 | 2026-12-25 | 0.36.0 (6a7b2c25) | What changed since scan 3: pyspec's lowering, liveness under VIEW and after a violation, the configuration reader, workers and checkpoints, the fixes to tlasm and `-backend`, the IR. `-mcp` had not changed | `.specular/specs/changes-0.36.0/` | about $28, 6 hours; no confirmation or classification phase |
| 5 | 2026-12-27 | 7f5bcfa80 (early 0.37.0) | The search again, after 0.37.0: workers, `-coordinator` and `-join`, checkpoints and `-recover`, `-jit`, how a check ends, cancel | `.specular/specs/search-0.37.0/` | about $45, 3.5 hours; no confirmation phase |
| 6 | 2026-12-29 | 0.38.0 (753bdfa89) | What changed since scan 5: `-partitions`, `-fpstop`, workers' claims, cancel, limits and the pause prompt, the memory watcher, tlasm in C | `.specular/specs/changes-0.38.0/` | about $47, 7 hours; no confirmation or classification phase |

Scans 1 and 2 ran before this page existed. Their rows come from the CHANGELOG, the git log and the scans' own reports. A row says "none" in the Issue column where the fix was made with no issue.

## Scan 1: 2026-12-17, Manyan 0.29.3

| Id | Issue | What was wrong | Fix | Release | Spec |
|---|---|---|---|---|---|
| S1-MC-1 (D-22) | none | Recovering a workers' checkpoint in one process with -metadir zeroed states not yet expanded; the report was wrong. | `7357598ad` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-MC-2 (D-1) | none | A worker that died while it held a batch made the search wait forever. | `5840fa3d9` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-MC-3 (D-2) | none | A worker that died while idle killed the search by SIGPIPE (exit 141), with no message. | `5840fa3d9` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-MC-4 (D-3) | none | After a level of wide states, a part of no state woke the workers forever with -workers. | `b327348e9` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-MC-5 (D-28) | none | A check that ended on an error deleted its last good checkpoint. | `7357598ad` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-MC-6 (D-29 to D-32) | none | A recovered check lost TLCSet registers, _POSSIBLE counts, -coverage counts and the expanded count, so its report differed. | `0d20b4ef1`, `874f6f931` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-MC-7 (D-11) | none | A -join worker that joined after all others left was never given states. | `745271eca` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-MC-8 (D-12) | none | A joined worker that stayed silent while it held a batch stopped the level forever. | `80ed24e45` | v0.33.0 | `.specular/specs/distributed-0.29.3/` |
| S1-MC-9 (D-7 variant) | none | TLCSet in an invariant counted twice when the search expanded a given-back state again. | `1c1f28e17` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-MC-10 (D-4) | none | An error found while the search helped at a level left the workers expanding the rest of the part. | `3fa40ace0` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-5 | none | Init slice headers were written past a worker's full results area; the check stopped. | `ee815eafe` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-6 | none | With -coverage, a worker with full results exited; the check ended with "a worker stopped". | `ee815eafe` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-7 | none | TLCSet in an invariant was lost or done twice when a worker gave a state back; totals changed with -workers. | `1c1f28e17` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-9 | none | The claim table was sized by the last level's successors; one state with many successors took up to 4 GiB. | `ee815eafe` (later `8e8200d06`) | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-10 | none | A joined worker read TLCGet("config").worker as 1, so the coordinator merged a different state space. | `4c28731ae` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-13 | none | Model IO in a joined worker ran in the worker's temp folder; values and files were wrong. | `3114f4ded` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-14 | none | The coordinator's merge ignored states that PickSuccessor marked explored; it counted one state too many. | `13fe8499f` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-15 | none | TLCGet("duration") in a joined worker counted from the worker's own start. | `d0deb18bb` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-16 | none | A recovered coordinator found the level counts again mid-level; workers read wrong counts and lost states. | `dccea06de` | v0.33.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-18 | none | A -join worker of the other byte order made the coordinator wait forever; it was not refused. | `4704ee3a6` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-19 | none | A joined worker exited 0 with its normal message when the coordinator was gone. | `4704ee3a6` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-20 | none | The coordinator used 100% CPU when accept() ran out of files. | `4704ee3a6` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-23 | none | A state that replay cannot rebuild gave a different trace in memory and with -metadir. | `2d9bb2e3e` | v0.33.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-24 | none | A full disk under -metadir killed the check with SIGBUS (exit 135) and no message. | `aefc72381` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-25 | none | -fpmem was not kept with -workers on levels of fewer than 256 states. | `a7ff13de0` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-33 | none | -checkpoint -gzip died of SIGPIPE (exit 141) when gzip stopped early. | `942ceef41` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-35 | none | A damaged checkpoint header with negative counts made -recover read past a buffer (crash or heap overflow). | `aefc72381` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-38 | none | -simulate ignored -recover and exited 0 when the checkpoint was missing. | `d0deb18bb` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-39 | none | -metadir checkpoints wrote the freed (zero) part of the store. | `d8e8c48e4` | v0.33.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-40 | none | -jit kept elements that do not fit a tuple pattern in CHOOSE and filters. | `8180321f4` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-41 | none | The -jit compiler inherited the worker pipes; the check waited for the compiler to end. | `87a162c16` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-42 | none | SIGINT or SIGTERM during a -jit build left workers, cc and temp files. | `d0deb18bb` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-44 | none | jit_abandon killed only the cc driver; its child processes and temp files stayed. | `d0deb18bb` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-45 | none | A failed flush of the -jit source file closed it twice and aborted the check. | `aefc72381` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-47 | none | Exit status 1 was missing from the documented exit status table. | `4704ee3a6` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-48 | none | -simulate -depth 0 ran 100 steps and a negative depth had no bound; TLC differs. | `d0b20b620` | v0.33.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-49 | none | -simulate num=0 or num=abc never ended, and num=-2 ran no behavior. | `d0b20b620` | v0.33.0 | `.specular/specs/distributed-0.29.3/` |
| S1-D-50 | none | With -depth -1 the error report printed the whole behavior; TLC prints the error state only. | `d0b20b620` | v0.33.0 | `.specular/specs/distributed-0.29.3/` |
| S1-CR-1 (same cause as D-9) | none | The claim table sized by the last level's successors made -workers use far more memory than one process. | `ee815eafe` (later `8e8200d06`) | v0.30.0 | `.specular/specs/distributed-0.29.3/` |
| S1-CR-7 (D-41 family) | none | A -jit build still running held the worker pipes; a re-fork stalled the check and the exit waited for the compiler. | `87a162c16`, `d0deb18bb` | v0.30.0 | `.specular/specs/distributed-0.29.3/` |

## Scan 2: 2026-12-21, Manyan 0.32.3

| Id | Issue | What was wrong | Fix | Release | Spec |
|---|---|---|---|---|---|
| S2-D-1 | none | A lazy function or filter kept in a LET or parameter was computed in the state where it was first read. | `937019e3c` | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-D-2 | none | With -strict, 0^n was 1 when n was past 64 bits. | `18be98dbd` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-3 | none | With -strict, a loop over an interval ending at 2^63-1 stepped past the end. | `0b5409156` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-4 | none | The size of an interval of more than 2^63 integers overflowed and counted as small. | `0b5409156` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-5 | none | With -strict, a configuration numeral past 64 bits was refused. | `0b5409156` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-6 | none | A path I!J that names an INSTANCE definition crashed the evaluator. | `3de73bae9` | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-D-7 | none | A fairness operator defined in a LET inside Spec crashed the check of a PROPERTY. | `3de73bae9` | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-D-8 | none | WF or SF in an instance with a substituted variable and a LET: ENABLED was wrong, so a verdict was wrong. | `937019e3c` | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-D-9 | none | WF or SF in an instance with a substituted variable stopped with "identifier is undefined" when the action used a LET. | `3de73bae9` | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-D-10 | none | A configuration value for a built-in definition, such as Nat, was ignored. | `fa41c4073` | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-D-11 | none | D(1) = 5 in the configuration made every call of D the whole table. | `fa41c4073` | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-D-12 | none | A configuration value was ignored for recursive, instanced and operator-argument calls. | `3de73bae9` | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-D-13 | none | AXIOM was evaluated as an ASSUME. | `3de73bae9` | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-D-14 | none | Len, Tail and SubSeq of a non-ASCII string counted UTF-8 bytes, not characters. | `3de73bae9` | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-D-15 | none | A SPECIFICATION conjunct I!Sp(1) was not followed; no initial predicate or no states. | `14efc57fd` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-16 | none | A SPECIFICATION with an operator replaced in the configuration (Sp <- Sp2) was refused. | `14efc57fd` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-17 | none | A SPECIFICATION whose conjuncts came from an operator parameter was refused. | `14efc57fd` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-18 | none | A fairness conjunct written with \/, =>, ~ or \E stopped the check (exit 75). | `96bd80c22` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-19 | none | A subexpression name into a function defined in an operator's LET gave an error or the wrong set. | `3de73bae9` | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-D-20 | none | A subexpression name A!2 of f[3, 1] selected the wrong operand. | `3de73bae9` | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-D-21 | none | Typed model values of different types compared as unequal where TLC raises an error. | `10f295fe8`; first listed as a known gap in c82844077 | v0.35.0 | `.specular/specs/semantics-0.32.3/` |
| S2-D-22 | none | A variable passed to a constant through a parameterized INSTANCE was accepted. | `501599cda` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-23 | none | A RECURSIVE operator that primes its parameter by UNCHANGED, a subscript or a call was accepted. | `07fddff8d`; manyan-sem: aedc9c675 | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-24 | none | A long chain of infix operators overflowed the C stack in the resolver. | `236e8350c` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-25 | none | A SYMMETRY set that TLC drops with a warning was applied; states and violations were lost. | `3de73bae9` | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-D-26 | none | A counterexample under SYMMETRY or VIEW named an action that did not take the step. | `ad3c5fbec` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-27 | none | ToString of a record in an ASSUME printed the fields in sorted order. | `b3a367d53` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-29 | none | JsonDeserialize read integers past 64 bits as 0; TLC keeps the low 32 bits. | `dac19e2cb`, `755f85c0b` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-30 | none | IOExecTemplate, IOEnvExecTemplate, IOSerialize and IODeserialize had no implementation. | `4c283a19c`, `d66fb4ffd` | v0.35.0 | `.specular/specs/semantics-0.32.3/` |
| S2-D-31 | none | With -strict and fairness, a constraint or -simulate hid a safety violation. | `e4b5313f7` | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-D-32 | none | With -strict, a non-ASCII string was compared with a tuple by its length in bytes. | `3de73bae9`; by the diff of strict_unequal, not named in its message | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-D-33 | none | With -strict, Init == TRUE in a module without variables was refused under INIT/NEXT. | `6ada9f779` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-34 | none | IOExec of a command that cannot start returned exit value 127 instead of failing. | `e45c67753` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-36 | none | Some readable jars in -DTLA-Library were not read, or read differently from Java. | `f4c7426e5` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-37 | none | The configuration reader accepted or refused some CONSTANT forms unlike TLC. | `cee61c69c` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-CR-1 | none | A LET name or argument computed in the next state (compiled code, TLCGet("level")) was reused in the current state. | `05f9629dc` | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-CR-2 | none | A LET definition computed from another one kept its current-state value when primed. | `05f9629dc` | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-CR-3 | none | SYMMETRY over a set that mixes model values and integers dropped states. | `05f9629dc` | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-CR-4 | none | An override D <- [M] E was ignored where SPECIFICATION or PROPERTY names I!D. | `05f9629dc`; regression repaired in 4add3d56b | v0.33.0 | `.specular/specs/semantics-0.32.3/` |
| S2-CR-5 | none | A configuration value or override was ignored for an action, fairness or property, or through an unnamed INSTANCE. | `05f9629dc`, `15354dd3e`; see also PR #224 | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-CR-6 | none | LongestCommonPrefix and ReplaceAllSubSeqs cut non-ASCII characters in two. | `669dc6a1b`, `348b1bbb1` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-MC-4 | none | With SYMMETRY, a liveness violation was missed: a regenerated successor got a stale fingerprint. | `5946026ac` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-MC-5 | none | An error in a primed part of compiled code left the next state's kept value read as the current one. | `bb282368c`, `669dc6a1b` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-MC-9 | none | A state-level definition kept by compiled code was read stale under a prime. | `669dc6a1b` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-MC-10 | none | A value kept for one choice of Init was read for the next; initial states were lost. | `669dc6a1b` | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S2-D-28 | #1004 | A record read from JSON or CSV with a field name that is not an identifier printed as a function. | PR #1046 | PR open | `.specular/specs/semantics-0.32.3/` |

Scan 2 also found MC-1, MC-6, MC-7, MC-8, MC-11, MC-12 and MC-13; each repeats a D or CR finding above (MC-1 is D-1, MC-11 is CR-2, MC-12 is CR-1, MC-6 is D-25, MC-7 is D-26, MC-8 is D-31, MC-13 is CR-3), so they have no row.

## Scan 3: 2026-12-24, next-0.36

Found in the features added after 0.32.3. Each was reproduced again by hand on a build of main (0.35.1) or, for `-backend`, which was not on main then, of next-0.36. Where TLC is the oracle (#337, #357, #358, #359), TLC was run on the same specs. A row's Release is "unreleased" once its fix is merged, "PR open" while the fix waits, and "not fixed" where nobody has started.

| Id | Issue | What was wrong | Fix | Release | Spec |
|---|---|---|---|---|---|
| S3-MC-6 | #318 | `-backend-pin` fails for a version that has left the latest index. | PR #333 | v0.36.0 | `.specular/specs/features-0.35.0/` |
| S3-MC-7 | #319 | `-backend-pin` mixes another system's older-release hash into a newer release's pin. | PR #334 | v0.36.0 | `.specular/specs/features-0.35.0/` |
| S3-MC-8 | #320 | Two simultaneous installs of the same checker version can make one fail with exit 255. | PR #335 | v0.36.0 | `.specular/specs/features-0.35.0/` |
| S3-MC-9 | #321 | A failed checker removal is reported as success and blocks all later installs. | PR #335 | v0.36.0 | `.specular/specs/features-0.35.0/` |
| S3-MC-16 | #322 | `-backend-pin` on an unreadable manifest replaces it, losing dependencies and other fields. | PR #329 | v0.36.0 | `.specular/specs/features-0.35.0/` |
| S3-CR-D-16 | #323 | A backend checker description with no usable `run` gives a false exit 0 and drops `-config`. | PR #330 | v0.36.0 | `.specular/specs/features-0.35.0/` |
| S3-CR-D-17 | #324 | `-backend tlc -config MDP.cfg` is refused as a Java option. | PR #331 | v0.36.0 | `.specular/specs/features-0.35.0/` |
| S3-CR-D-18 | #325 | `-backend-list -all` marks a version installed when only another version is. | PR #753 | PR open | `.specular/specs/features-0.35.0/` |
| S3-CR-D-19 | #326 | `-backend tlc -- -metadir X` runs TLC with Manyan's scratch directory instead of `X`. | PR #332 | v0.36.0 | `.specular/specs/features-0.35.0/` |
| S3-CR-D-20 | #327 | A checker killed by a signal gives exit 255 with no explanatory message. | PR #573 | v0.36.2 | `.specular/specs/features-0.35.0/` |
| S3-CR-D-21 | #328 | Backend install fails when URLs contain brackets or braces, or a relative home contains a colon. | PR #754 | v0.36.4 | `.specular/specs/features-0.35.0/` |
| S3-MC-2 | #336 | An unreadable manifest or lock is treated as absent, wiping dependencies with exit 0. | PR #362 | v0.35.2 | `.specular/specs/features-0.35.0/` |
| S3-MC-11 | #337 | A temporal conjunct in the specification that TLC refuses passes with exit 0. | PR #370 | v0.35.2 | `.specular/specs/features-0.35.0/` |
| S3-MC-13 | #338 | Declaring a module name twice in the C IR builder aborts the host process. | PR #365 | v0.35.2 | `.specular/specs/features-0.35.0/` |
| S3-CR-D-24 | #339 | A join worker overwrites and deletes any file path a coordinator names, even without `-allow-io`. | PR #361 | v0.35.2 | `.specular/specs/features-0.35.0/` |
| S3-MC-1 | #340 | A failed `-sync` write leaves some new module files beside the old lock. | PR #368 | v0.35.2 | `.specular/specs/features-0.35.0/` |
| S3-MC-3 | #341 | `-remove` and `-sync` report success when a module file cannot be deleted. | PR #363 | v0.35.2 | `.specular/specs/features-0.35.0/` |
| S3-MC-5 | #342 | The lock file differs when only the order of dependency keys changes. | PR #757 | v0.36.6 | `.specular/specs/features-0.35.0/` |
| S3-MC-10 | #343 | Killing Manyan by SIGTERM or SIGINT leaves scratch directories behind. | PR #574 | v0.36.2 | `.specular/specs/features-0.35.0/` |
| S3-MC-12 | #344 | The vacuity lint misses a dead action that uses `ENABLED` and flags parts only `ENABLED` reads. | PR #610 | v0.36.2 | `.specular/specs/features-0.35.0/` |
| S3-MC-14 | #345 | The C IR check leaves the caller's result struct unwritten when it returns an error. | PR #367 | v0.35.2 | `.specular/specs/features-0.35.0/` |
| S3-MC-15 | #346 | An IR builder with an unclosed nested module is accepted and later fails with a misleading error. | PR #655 | v0.36.2 | `.specular/specs/features-0.35.0/` |
| S3-CR-D-4 | #347 | `-add` replaces a symlinked manifest with a regular file and widens its permissions. | PR #749 | v0.36.2 | `.specular/specs/features-0.35.0/` |
| S3-CR-D-7 | #348 | Rewriting the manifest corrupts surrogate pairs, NULs and large integers in unknown fields. | PR #371 | v0.35.2 | `.specular/specs/features-0.35.0/` |
| S3-CR-D-8 | #349 | Malformed manifest JSON is accepted, and `-add` can write back invalid JSON. | PR #751 | v0.36.7 | `.specular/specs/features-0.35.0/` |
| S3-CR-D-23 | #350 | `-workers 2` or `-workers 4` can be dozens of times slower on a narrow-then-wide state graph. | PR #364 | v0.35.2 | `.specular/specs/features-0.35.0/` |
| S3-CR-D-25 | #351 | One flipped bit in a checkpoint file can crash `-recover` or silently change counts. | PR #366 | v0.35.2 | `.specular/specs/features-0.35.0/` |
| S3-CR-D-33 | #352 | The vacuity lint gives no warning for a top-level implication property whose antecedent is false initially. | PR #647 | v0.36.2 | `.specular/specs/features-0.35.0/` |
| S3-CR-D-34 | #353 | The vacuity lint misses a dead call of a parametrised action when other calls fire. | PR #613 | v0.36.2 | `.specular/specs/features-0.35.0/` |
| S3-CR-D-35 | #354 | `-strict` refuses `\\AA` properties although the release notes say they are checked. | PR #734 | PR open | `.specular/specs/features-0.35.0/` |
| S3-CR-D-36 | #355 | Under `-strict`, a violated `\\EE` property reached through an operator call is reported under the wrong name. | PR #733 | PR open | `.specular/specs/features-0.35.0/` |
| S3-CR-D-39 | #356 | With VIEW and CONSTRAINT together, the printed liveness counterexample differs from TLC's. | PR #785, PR #797 | v0.36.4 | `.specular/specs/features-0.35.0/` |
| S3-CR-D-40 | #357 | A VIEW that fails on the initial state lists one more nested position than TLC. | PR #649 | v0.36.2 | `.specular/specs/features-0.35.0/` |
| S3-CR-D-41 | #358 | A POSTCONDITION or ALIAS defined as a literal is refused or mis-printed, unlike TLC. | PR #604 | v0.36.2 | `.specular/specs/features-0.35.0/` |
| S3-CR-D-42 | #359 | An unassigned primed variable in a fairness or `ENABLED` subscript gives a wrong nested-position list. | PR #660 | v0.36.2 | `.specular/specs/features-0.35.0/` |
| S3-CR-6 | #360 | A temporal property with `IF` or a state-dependent quantifier lists the wrong nested positions on an error. | PR #645 | v0.36.2 | `.specular/specs/features-0.35.0/` |

## Scan 4: 2026-12-25, Manyan 0.36.0

Found in what changed for 0.36.0. Each was reproduced again by hand on 0.36.0 and on main at af61ccc4, with TLC a121004 where it is the oracle. #667 needed gdb to force the interleaving and #669 a stand-in for `rm`. pyspec, the configuration reader, exit statuses and state between two checks were read and tested, not model-checked.

| Id | Issue | What was wrong | Fix | Release | Spec |
|---|---|---|---|---|---|
| S4-MC-2 | #666 | A `-join` worker reads past the coordinator's message and can write a file named from heap bytes. | PR #676 | v0.36.1 | `.specular/specs/changes-0.36.0/` |
| S4-MC-6 | #667 | `-backend-install` segfaults when the install is removed between its two checks. | PR #678 | v0.36.2 | `.specular/specs/changes-0.36.0/` |
| S4-D-1 | #621 | A `-join` worker removes any file named after a NUL in a file name, past #339's check. | PR #653 | v0.36.1 | `.specular/specs/changes-0.36.0/` |
| S4-D-2 | #618 | `SYMMETRY C` with `CONSTANT C = {}` segfaults. | PR #648 | v0.36.1 | `.specular/specs/changes-0.36.0/` |
| S4-D-3 | #619 | With a VIEW, a `~>` property under WF is reported violated; no behavior violates it. | PR #684 | v0.36.2 | `.specular/specs/changes-0.36.0/` |
| S4-D-4 | #622 | pyspec: an instanced module's `Constant` default replaces the root's constant of the same name. | PR #720 | v0.36.2 | `.specular/specs/changes-0.36.0/` |
| S4-D-5 | #623 | pyspec: `instance()` puts the module's invariants and fairness in the root's cfg, so a valid spec is refused. | PR #707 | v0.36.2 | `.specular/specs/changes-0.36.0/` |
| S4-D-6 | #629 | pyspec: a chain of 1200 operators ends in a Python RecursionError traceback. | PR #713 | v0.36.4 | `.specular/specs/changes-0.36.0/` |
| S4-D-7 | #624 | `CONSTANT P <- TRUE` is refused where P takes parameters. | PR #685 | v0.36.2 | `.specular/specs/changes-0.36.0/` |
| S4-D-8 | #625 | A constant replaced by an operator and named as an invariant is "not defined". | PR #687 | v0.36.2 | `.specular/specs/changes-0.36.0/` |
| S4-D-9 | #630 | `C <- TRUE` hides that C was replaced, so a cfg TLC refuses is checked. | PR #683 | v0.36.2 | `.specular/specs/changes-0.36.0/` |
| S4-D-10 | #626 | A NUL in a cfg string constant is read as byte 0x01, so two different strings compare equal. | PR #680 | v0.36.2 | `.specular/specs/changes-0.36.0/` |
| S4-D-11 | #631 | An invariant replaced by a Boolean constant keeps the replaced definition's level and is refused. | PR #688 | v0.36.2 | `.specular/specs/changes-0.36.0/` |
| S4-D-12 | #632 | `ALIAS` naming a constant prints another error than TLC. | PR #712 | v0.36.4 | `.specular/specs/changes-0.36.0/` |
| S4-D-13 | #627 | A failing Assert in an unfingerprintable value of a liveness property gives the wrong exit status. | PR #689 | v0.36.2 | `.specular/specs/changes-0.36.0/` |
| S4-D-14 | #633 | A tlasm.json rewrite changes 2^53+1 to 2^53. | PR #702 | v0.36.2 | `.specular/specs/changes-0.36.0/` |
| S4-D-15 | #634 | A tlasm.json rewrite writes `1e400` as `inf`, which is not JSON. | PR #702 | v0.36.2 | `.specular/specs/changes-0.36.0/` |
| S4-D-16 | #628 | tlasm's JSON parser reads past a text that ends in a backslash inside a string. | PR #668 | v0.36.1 | `.specular/specs/changes-0.36.0/` |
| S4-D-17 | #635 | Two `-sync` at once share `PATH.tmp` and one can fail "cannot write". | PR #696 | v0.36.2 | `.specular/specs/changes-0.36.0/` |
| S4-D-18 | #636 | A module `-add` cannot remove leaves the new modules installed with no lock. | PR #691 | v0.36.2 | `.specular/specs/changes-0.36.0/` |
| S4-D-19 | #637 | `-backend` with a positional `{config}` and no cfg runs the checker with no module and exits 0. | PR #677 | v0.36.2 | `.specular/specs/changes-0.36.0/` |
| S4-D-20 | #638 | A backend release name with a quote makes installed.json invalid, and every install repeats. | PR #706 | PR open | `.specular/specs/changes-0.36.0/` |
| S4-D-21 | #639 | `manyan_error_at()` keeps the previous check's location after a refused check. | PR #708 | PR open | `.specular/specs/changes-0.36.0/` |
| S4-D-22 | #640 | pyspec: a second `model()` of one name silently replaces the first. | PR #710 | v0.36.4 | `.specular/specs/changes-0.36.0/` |
| S4-D-24 | #669 | A removal stopped part-way leaves a half install that counts as installed. | PR #695 | v0.36.2 | `.specular/specs/changes-0.36.0/` |

## Scan 5: 2026-12-27, Manyan 7f5bcfa80

Run on early 0.37.0. Its issues were filed and fixed at the time; these rows were added with scan 6, from the run's findings and the issues. The fix and release of each are the issue's and the CHANGELOG's.

| Id | Issue | What was wrong | Fix | Release | Spec |
|---|---|---|---|---|---|
| S5-MC-1 | #1469 | With `-workers`, the report of an error left out the workers' counts of the level (`-coverage`, `_POSSIBLE`, `TLCGet("all")`). | PR #1558 | v0.38.0 | `.specular/specs/search-0.37.0/` |
| S5-MC-2 | #1467 | With `-workers`, an action's register writes counted twice when a successor's invariant set a register. | PR #1484 | v0.37.2 | `.specular/specs/search-0.37.0/` |
| S5-MC-3 | #1466 | With `-workers`, a register an initial-state invariant set was not seen by the workers; states were lost. | PR #1483 | v0.37.2 | `.specular/specs/search-0.37.0/` |
| S5-MC-4 | #1474 | A worker that died holding a claim others wait on hung the check. | PR #1529 | v0.38.0 | `.specular/specs/search-0.37.0/` |
| S5-MC-6 | #1470 | A `-join` worker could exit 255 when the check ended on a violation. | PR #1501 | v0.37.4 | `.specular/specs/search-0.37.0/` |
| S5-MC-7 | #1475 | A DONE for a batch the peer did not hold made the coordinator's held count negative. | PR #1519 | v0.38.0 | `.specular/specs/search-0.37.0/` |
| S5-MC-8 | #1441 | With `-metadir` and workers, a worker's store chunk below the let-go boundary was not checkpointed; `-recover` lost states. Known before the scan. | PR #1447 | v0.37.0 | `.specular/specs/search-0.37.0/` |
| S5-MC-9 | #1473 | `-recover` forgets the last liveness prefix check, so a violation is reported early with other counts. | none | not fixed | `.specular/specs/search-0.37.0/` |
| S5-MC-10 | #1476 | A recovered check lost the tableau graphs `-coverage` counts by. | PR #1562 | v0.38.0 | `.specular/specs/search-0.37.0/` |
| S5-MC-11 | #1477 | `-recover` forgot the states marked explored at a `PickSuccessor` prompt. | PR #1482 | v0.37.3 | `.specular/specs/search-0.37.0/` |
| S5-MC-12 | #1478 | Workers forked by the mid-search temporal check keep allocating in the permanent arena. | none | not fixed | `.specular/specs/search-0.37.0/` |
| S5-MC-13 | #1479 | `manyan_cancel` with no check running ended the host process with 130. | PR #1539 | v0.38.0 | `.specular/specs/search-0.37.0/` |
| S5-MC-14 | #1480 | A `manyan_cancel` just after `manyan_check` was entered was dropped. | PR #1539 | v0.38.0 | `.specular/specs/search-0.37.0/` |
| S5-MC-16 | #1471 | SIGPIPE ended a check with its run directory left behind. MC-5, the same end through a worker's death, is folded in. | PR #1492 | v0.37.4 | `.specular/specs/search-0.37.0/` |
| S5-MC-17 | #1472 | `TLCSet("pause", TRUE)` served no limit and no cancel until enter. | PR #1497 | v0.37.4 | `.specular/specs/search-0.37.0/` |

## Scan 6: 2026-12-29, Manyan 0.38.0

What changed from scan 5 to 0.38.0 that no scan had modelled. Specular modelled `-partitions`, `-fpstop`, workers' claims, cancel, limits and the pause prompt, the memory watcher and tlasm; the flags, backends and library split were also tried by hand. Each row was reproduced on 0.38.0; releases are as of 2026-12-30. #1650, concurrent tlasm commands losing a dependency, was filed first by the session writing the tlasm design spec (#1648); the scan found it too.

| Id | Issue | What was wrong | Fix | Release | Spec |
|---|---|---|---|---|---|
| S6-HAND-1 | #1653 | tlasm: a `tlasm_modules` that is a symlink made `-sync` delete and overwrite files outside the project. | eaa1838ba | v0.38.1 | none |
| S6-D-19 | #1654 | tlasm: a failed `-sync`, `-add` or `-remove` leaves `tlasm_modules` changed. | none | not fixed | `.specular/specs/changes-0.38.0/` |
| S6-D-17 | #1655 | tlasm: a `.gitattributes` that export-ignores itself makes the https path install other files and lock another hash than git. | none | not fixed | `.specular/specs/changes-0.38.0/` |
| S6-D-20 | #1656 | tlasm: rewriting `tlasm.json` cuts a key at `\u0000` and writes a lone surrogate as invalid UTF-8. | none | not fixed | none |
| S6-D-22 | #1657 | tlasm: `tlasm.json` or `tlasm.lock` with a NUL byte and then garbage is accepted. | none | not fixed | none |
| S6-D-21 | #1658 | tlasm, source build: a `.gitattributes` symlink to `/dev/zero` is read until out of memory. | none | not fixed | none |
| S6-D-23 | #1659 | A bare `-backend-pin NAME` replaces a pinned hash that the index disagrees with. | none | not fixed | none |
| S6-HAND-2 | #1661 | `-partitions`: the "actual fingerprints" collision estimate counts only the coordinator's states. | none | not fixed | none |
| S6-D-9 | #1662 | `-fpwidth` 96 and 128 print the 64-bit collision estimates. | none | not fixed | none |
| S6-HAND-3 | #1663 | The release binary's `-join` does not connect to `127.1:PORT` or `0x7f000001:PORT`. | none | not fixed | none |
| S6-HAND-4 | #1664 | tlasm: a killed `-sync` leaves `*.tmpPID` files that later syncs keep. | none | not fixed | none |
| S6-HAND-5 | #1665 | `IOSerialize` with compression to a path that cannot be written ends Manyan by SIGPIPE with no report. | none | not fixed | none |
| S6-HAND-6 | #1666 | The release binary's `-backend-install` still runs the system `tar`. | none | not fixed | none |
| S6-D-3 | #1670 | `-partitions`: a check stopped by `-timeout` or `-memory` reports 1 distinct state. | none | not fixed | `.specular/specs/changes-0.38.0/` |
| S6-D-11 | #1673 | Library: `manyan_cancel` from a signal handler is ignored while `TLCSet("pause", TRUE)` waits. | none | not fixed | `.specular/specs/changes-0.38.0/` |
| S6-HAND-7 | #1674 | tlasm: a read error while unpacking is ignored, so `-sync` installs an empty module and locks its hash. | none | not fixed | none |
| S6-HAND-8 | #1675 | tlasm: `-sync -frozen` on a lock with no `requires` removes every module and exits 0. | none | not fixed | none |
| S6-D-7 | #1676 | `-coordinator` with `-metadir -fpstop`: every worker refuses the model and the check never ends. | none | not fixed | none |
| S6-D-8 | #1677 | `-fpstop -recover` with too small a set prints "0 states generated". | none | not fixed | `.specular/specs/changes-0.38.0/` |
| S6-D-10 | #1678 | `-fpstop` with `-fpmem` below 10 bytes never ends. | none | not fixed | `.specular/specs/changes-0.38.0/` |
| S6-D-2 | #1679 | `-partitions`: under SYMMETRY nearly every state goes to one partition. | none | not fixed | none |
| S6-D-1 | #1680 | `-partitions`: `Print` output is printed again when an error's behavior is rebuilt. | none | not fixed | `.specular/specs/changes-0.38.0/` |
| S6-D-15 | #1681 | Under `ulimit -f`, `-memory` with `-workers` ends the check by SIGXFSZ with no message. | none | not fixed | `.specular/specs/changes-0.38.0/` |
| S6-D-27 | #1682 | A bare `-backend-pin NAME` pins an installed older version, not the latest index's. | none | not fixed | none |
| S6-D-28 | #1683 | `-join` with a port that is no port waits 60 s, then says only "cannot reach". | none | not fixed | none |
| S6-D-29 | #1684 | `-workers` and `-stack` values past int wrap. | none | not fixed | none |
| S6-D-33 | #1686 | `Serialize` after a short write reports an unrelated errno. | none | not fixed | none |
| S6-D-25 | #1690 | tlasm on a case-insensitive file system: a module renamed only in case is left out of `tlasm_modules`, exit 0. | none | not fixed | `.specular/specs/changes-0.38.0/` |
| S6-D-14 | #1691 | `-fpstop` with a liveness property that prints: the stop writes no checkpoint. | none | not fixed | `.specular/specs/changes-0.38.0/` |
| S6-D-12 | #1738 | Library: a signal of the host's makes a check with a dead worker wait for ever. | none | not fixed | `.specular/specs/changes-0.38.0/` |
| S6-D-4 | #1746 | `-partitions`: a partition waiting on a hung peer never ends after the coordinator has given up. | none | not fixed | `.specular/specs/changes-0.38.0/` |
| S6-D-30 | #1747 | `-partitions` is silently ignored with `-simulate`. | none | not fixed | none |
| S6-HAND-9 | #1748 | tlasm: a tar cut at an entry boundary installs fewer modules and exits 0. | none | not fixed | none |

## Not reproduced, not a bug, or folded

| Id | Issue | Reason | Fix | Release | Spec |
|---|---|---|---|---|---|
| S1-D-8 | none | ENV_LIMITED: a stale read of the shared fingerprint table needs arm64 and a rare timing; not reproduced here. | none; no fix in the sources | not a bug / unknown | `.specular/specs/distributed-0.29.3/` |
| S1-D-26 | none | ENV_LIMITED: an int overflow near 2^31 states; not reproduced here. | none; no fix in the sources | not a bug / unknown | `.specular/specs/distributed-0.29.3/` |
| S1-D-34 | none | ENV_LIMITED: checkpoints lack fsync and a checksum; harm needs a power loss, not reproduced here. | none; no fix in the sources | not a bug / unknown | `.specular/specs/distributed-0.29.3/` |
| S1-D-27 | none | MASKED: a liveness batch moves data to anonymous memory under -metadir; no harm seen. | none; no fix in the sources | not a bug / unknown | `.specular/specs/distributed-0.29.3/` |
| S1-D-46 | none | MASKED: jit_on stays set after reset_check; every check runs in a fresh process. | none; no fix in the sources | not a bug / unknown | `.specular/specs/distributed-0.29.3/` |
| S1-D-17 | none | False positive: real workers never send the short or huge frames. | none; no fix in the sources | not a bug / unknown | `.specular/specs/distributed-0.29.3/` |
| S1-D-21 | none | False positive: no code that runs while the handler dangles can jump through it. | none; no fix in the sources | not a bug / unknown | `.specular/specs/distributed-0.29.3/` |
| S1-D-36 | none | False positive: recovering under a changed model or -fp is a documented precondition. Not a bug. | none; no fix in the sources | not a bug / unknown | `.specular/specs/distributed-0.29.3/` |
| S1-D-37 | none | False positive: TLC 1.8.0 also dumps only the states after the checkpoint. Not a bug. | none; no fix in the sources | not a bug / unknown | `.specular/specs/distributed-0.29.3/` |
| S1-D-43 | none | False positive: a -join worker never starts a JIT build. | none; no fix in the sources | not a bug / unknown | `.specular/specs/distributed-0.29.3/` |
| S1-CR-6 | none | False positive: worker lookups against on-disk fingerprint runs are consistent. | none; no fix in the sources | not a bug / unknown | `.specular/specs/distributed-0.29.3/` |
| S1-CR-8 | none | False positive: the three liveness-job hazards cannot be reached or change no report. | none; no fix in the sources | not a bug / unknown | `.specular/specs/distributed-0.29.3/` |
| S2-D-35 | #20 (closed; covers unpaired surrogates, per the scan) | A lone UTF-16 surrogate in JSON becomes invalid UTF-8 (ED A0 80); TLC prints ?. No confirmation record in persistent-findings. | unknown | unknown | `.specular/specs/semantics-0.32.3/` |
| S2-D-38 | none | Masked: memcpy from a NULL pointer with size 0 aborts only the sanitizer build. | `0fbed16a9` (also `ecc3e9c5b`) | v0.33.2 | `.specular/specs/semantics-0.32.3/` |
| S3-MC-0 (Apalache repeated `-inv`) | none | A repeated `-inv` under the Apalache backend made Apalache reject the command. Not reproduced: with my fake index every variant exited 1 the same way. | none | none | `.specular/specs/features-0.35.0/` |
| S3-CR-D-30 | none | A library check with `.metadir` on a full disk killed the host process (`_exit(255)` from the SIGBUS handler). Not reproduced on main or next-0.36: `manyan_check` returned 255 and the host lived. | none | none | `.specular/specs/features-0.35.0/` |
| S3-CR-9 | folded | A bundle of tlasm, backend, worker and checkpoint defects. Each part has its own row above (#336, #348, #349, #339, #351, #323, #324). | see those rows | see those rows | `.specular/specs/features-0.35.0/` |
| S3 `-C` runaway (not a Manyan bug) | none | A hunt with `-C` whose invariant fails in most states wrote two 6.7 GB logs in 10 minutes. TLC's `-continue` prints every violation too, at the same size per violation (53 KB against 55 KB). Cap the output of such a hunt. | none | none | `.specular/specs/features-0.35.0/` |
| S4-D-23 | folded | Two modules with `WF_vars` give "SPECIFICATION twice": a consequence of S4-D-5, in #623. | none | none | `.specular/specs/changes-0.36.0/` |
| S4-MC-1, MC-3, MC-4, MC-5, MC-7 | folded | The models' names for S4-D-1, D-3, D-17, D-18 and D-24. | none | none | `.specular/specs/changes-0.36.0/` |
| S4 CheckpointAtomic | none | A power loss after the rename leaves a bad checkpoint: S1-D-34 again. `-recover` checks the sums (#351). | none | none | `.specular/specs/changes-0.36.0/` |
| S4-CR-3 | none | Level parts and checkpoint sums: nothing found by reading or by ten damaged checkpoints; the checkpoint models were not exhaustive. | none | none | `.specular/specs/changes-0.36.0/` |
| S4-CR-5 to CR-8 | none | Groups for the configuration, pyspec, exit status and state between two checks. Not explored beyond the rows above: the confirmation phase was stopped. Look again. | none | none | `.specular/specs/changes-0.36.0/` |
| S4 bounded searches | none | Not exhaustive: that a VIEW misses no violation (`ViewVerdictComplete`), and the larger `-join` and checkpoint searches. No violation seen. | none | none | `.specular/specs/changes-0.36.0/` |
| S5-MC-5 | folded | A worker's death between the alive check and the write ends the search by SIGPIPE: the same end as #1471. | see MC-16 | see MC-16 | `.specular/specs/search-0.37.0/` |
| S5-MC-15 | none | A `manyan_cancel` that arrives after "No error has been found" is printed, while `manyan_check` still runs, returns 130. No issue was filed. | none | none | `.specular/specs/search-0.37.0/` |
| S6-D-18 | #1650 | Concurrent `-add` loses a dependency: filed before the scan reported it. | none | none | `.specular/specs/changes-0.38.0/` |
| S6-D-34 | #1685 | Two module arguments, the last wins: a duplicate of #1278. | none | none | none |
| S6-D-16 | none | The default budget is at most half of a small cgroup: as `docs/manual.md` says. | none | none | `.specular/specs/changes-0.38.0/` |
| S6-PARTITIONS-5 | none | A full partition stops with no counts: the manual promises none. | none | none | `.specular/specs/changes-0.38.0/` |
| S6-D-13 | none | The `MANYAN_DIE_CLAIMED` test hook is in the release binary: only its environment variable reaches it. | none | none | none |
| S6-D-5, D-6, D-24, D-26, D-31, D-32, D-35 to D-37 | none | Read in the code only, not reproduced. Look again. | none | none | `.specular/specs/changes-0.38.0/` |
| S6 bounded searches | none | Not exhaustive: workers' death and cancel at any step, and the liveness hunts without SYMMETRY and with the search killed (30 minutes each). No violation beyond the rows above. | none | none | `.specular/specs/changes-0.38.0/` |

## How to add a row

After each scan, add its findings here in the same change that adds its models. A scan that ran gets one section, with a row for each bug and nothing else.

1. Put the models in `.specular/specs/<name>-<version>/`, where `<name>` says what the scan looked at and `<version>` is the Manyan it ran on. Keep the hand-made `.tla` and `.cfg` files; leave out `MC_TTrace_*` files and the run's `output/`. Specular writes into `.specular/specs/<project>/` by default, so after each scan move that folder to `.specular/specs/<name>-<version>/`; the next scan then cannot overwrite it. Add a line to the Scans table.
2. Reproduce each finding yourself before it gets a row: with Manyan, and with TLC or manyan-sem where one is the oracle. File one issue for each real bug, with the smallest reproducer, in the milestone of the release that should carry the fix (`GIT.md`).
3. Add one row per bug: the scan's own id with the scan's number in front (`S4-MC-3`), the issue as `#N`, what was wrong in one line, the fix as `PR #N` (or a commit hash, when there was no PR), the first release that has it or "unreleased", and the folder of the models.
4. A finding that did not reproduce, is a choice, or repeats another row goes in the last section with the reason. Do not leave it out: the next scan should not find it again and spend an hour on it.
5. When a fix lands, change its row: the PR, then the release at the release.

If a row has no fix after two releases, say why in its issue.
