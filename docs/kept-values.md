# Kept values and level shortcuts

The checker keeps a value, or skips an evaluation, wherever it judges that
nothing it read can change. A wrong judgement shows as a wrong verdict or a
wrong state count (#1125, #1157). This lists each place, what it assumes and
what checks that. All are in manyan.c.

## The judgements

| Judgement | Says | Trap |
|---|---|---|
| `expr_level`, `def_level` | SANY's level | `x * 1` and `x' * 1` are level 0: Naturals defines `a*b == TRUE`. Keep this one for what must copy TLC (semantic and config errors), not to decide what is kept |
| `level_bound` | TLC's bound, which counts every argument (`getLevelBound`) | has to follow operators given as arguments, LAMBDAs and junctions (#1183) |
| `def_scan`, `expr_scan` | what is read: `SCAN_STATE` a variable, `SCAN_STEP` a next state, `SCAN_IMPURE`, `SCAN_PRINTS`, `SCAN_PARAM` | the one to ask before keeping a value |
| `subst_varies` | a substitution is more than what it replaces | asks all three: level, scan and bound |
| `subst_level` | the level through instances | a walk within a walk must restore the outer walk's marks (#1176) |

## Kept across states

| Where | Assumes | Checked by |
|---|---|---|
| `cache_def` (`d->cache`), `constant_def` | a definition of no parameters is constant | `def_level` 0 and TLC's bound 0; not if computing it ran `TLCSet` (`uncached`) |
| start-up pass over constant definitions | it can be evaluated before any state | evaluated at level 1, as TLC (#1169); one that fails is left `uncached` |
| `memo_call` scalar table, `vmemo_call`, and through an instance `memo_try` | a call of a constant operator, written `Op(a)` or `I!Op(a)`, depends on its arguments alone | `memo_candidate`: `def_level` 0, loops, no `SCAN_STATE`; `memo_path`: no substitution that `subst_varies`; a run with an effect is not kept |
| `inst_consts`, `I!D` | TLC computed it at start-up | filled for what `level_bound` allows |
| `ev_fixed` (`e->value`) | a set of literals, constants and cached definitions | `fixed_expr`; never inside an instance |
| `TLCCache` | TLC's own table | `expr_level`, the same as TLC, on purpose |

## Kept for one state or one step

| Where | Assumes | Checked by |
|---|---|---|
| `state_def` (`kept_at`) | one value per state, unprimed and primed | `def_level` 1, not `SCAN_STEP`, `IMPURE` or `PRINTS`; the state is compared |
| `state_memo_call` | a BOOLEAN call depends on the state and its arguments | `state_memo_def` as above; `state_memo_path` refuses primed substitutions; `memo_epoch` |
| `substitution_value` (`in->kept`, `subst_memos`) | a substitution has one value per state | `subst_kept`: level 1 and not `SCAN_STEP` |
| compiled `fr_kept` | TRUE or FALSE once per state | `fast_level`; `fast_stamp` moves when the state is primed or assigned |

## Kept by what was read while evaluating

| Where | Assumes | Checked by |
|---|---|---|
| `force`, `kept_value` (LET names, operator arguments) | a value that read no state is good for good | `state_reads`, `moving_reads`, `lazies_made` counted at run time; `force_impure` for effects. The rules are the comment above `force` |
| `lambda_memo` | a function applied to the same argument gives the same value | the same counters, and the states compared; not `IMPURE`, `PRINTS` or `PARAM` |
| `ENABLED` | its primes are its own | instance memos refuse `enabled_mark` chains; `force` keeps what TLC keeps there, by default only |

## Coverage

`make test-kept` (tests/fuzz_kept.py) runs random models against
themselves with expressions moved into each of these places, and fails when
a guard of `memo_candidate`, `subst_varies`, `substitution_value`,
`state_def`, `def_fast_level` or the start-up level is removed.

It does not reach `TLCCache`, simulation, coverage, symmetry or
distributed runs.
