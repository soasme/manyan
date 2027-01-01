# -jit

`manyan -jit` compiles a check as it runs and checks with the compiled
code. Its report is the same as without it: every state count, verdict,
trace, exit code and printed value. It is opt-in, and pre-1.0: what it
compiles, and how, changes from release to release. `-comp`, its old
name, is the same and will go.

## What it does now

- Where every variable has a fixed layout ([layout.md](layout.md)), the
  search keeps packed states and runs the lowered actions and invariants on
  their words, as `MANYAN_LAYOUT=lower` does. A state or action the
  lowered code cannot take is the engine's, which reports what it reports
  without `-jit`. Each action lowers, or none does: a model of which one
  does not runs as the engine with the JIT below.
- The lowered actions are written as C, which cc builds in the background
  once the check has run 0.2 s (a short check builds nothing); each action
  runs as its code once it is loaded, and before that as its tree. A part
  the code does not write itself is the tree's, by a call back.
- What does not lower is the JIT's: once the check has run about twice as
  long as compiling would take, it compiles the checks, guards and actions
  of the engine's trees, the check going on meanwhile, in the workers too.
- One worker only for the packed search; with `-workers`, `-simulate`,
  `-coordinator`, `-partitions` or a temporal property (whose check would
  unpack each state again) the packed search is off, and the JIT runs alone.

manyan-comp.c builds the generated C with the system's C compiler (`cc`, or
`MANYAN_JIT_CC`) and loads it; manyan-comp.h is its interface. Without a
compiler, or where Manyan cannot fork (Windows without Cygwin,
WebAssembly), it warns and checks as without it.

## Testing

`make test-jit` runs the conformance suite with `-jit`, which must report
what the suite expects without it: with `MANYAN_JIT_AFTER=0`, the JIT's
code built at once, and again with `MANYAN_COMP_WAIT=1` as well, the
lowered code built at the first state and waited for, so that a short test
runs it. `tests/lowered.py` fails a test that says its actions lower if
one is given up. `MANYAN_LAYOUT=compare` with `-jit` checks each lowered action's successors against the engine's. Goal and progress:
[#1645](https://github.com/soasme/manyan/issues/1645).

## Next: the whole step as code

Today the code is the action alone: each successor's words go back to
`ly_expand`, which fingerprints them (`ly_fp`, walking each layout),
looks them up (`fp_find`), checks the lowered invariants and constraints
by walking their trees (`ly_checks`), and adds them (`ly_add`). That part
costs about what the action does, so a model gains little unless its
actions are heavy (PaxosCommit: 13 s to 7 s; most others about even).

The step to come writes all of it per model, in order:

1. **Invariants and constraints as code**, as the actions are: one
   function each over the successor's words.
2. **The fingerprint as code**: per variable, its layout's hash unrolled
   with the tables it reads (`eh`, `ph`, `kh`) given to the code, and the
   variables the action leaves alone hashed once per state. It must equal
   `fingerprint` of the values, as `ly_fp` does, so that a state packed
   and the same state boxed are one state.
3. **The successor's end as code**: each action's successor, once
   written, is fingerprinted, checked and handed on in the same function.

The interface between the code and the checker is one call for a
successor, `found(words, fp)`, whose answer says it was seen, new, or
the engine's (not packed, outside the constraints, or a step the engine
must take), and one for what the code cannot do. The code never touches
the seen-set or the queue, so a worker of the parallel search
([specs/comp-parallel](../specs/comp-parallel)) runs the same code with
its own `found`, which claims the state in the shared table.

The generated C is safe-c checkable from this step on: the state's words
and the tables come in one struct of counted arrays, and `make test-jit`
runs safecc on the code made for PaxosCommit and a few arena models.

## Tried: unboxed values in generated code (no gain)

The JIT's C works on boxed `Value *` and calls back through `JitApi`
(equality, membership, apply, update). Keeping integers, Booleans, model
values and small functions as machine words in the code would save what
that costs, and only that. Measured first, as total Ir of `valgrind
--tool=cachegrind --cache-sim=no`, one worker, on the Replication models
of tlaplus-arena (Raft models of `69ad9d6`, `standard-raft/*.cfg`, and
LedgerChaining of `fe199dc`); each gives the same verdict and state counts
with and without `-jit`:

| model | Ir main | Ir main `-jit` | generated code + its callbacks, main `-jit` | same, with #2103 |
|---|---|---|---|---|
| PullRaft | 92.2 G | 90.3 G | 2.8% | 9.9% |
| PullRaftVariant2 | 130.4 G | 128.0 G | 2.4% | 8.6% |
| RaftFsync | 155.1 G | 152.9 G | 2.0% | 6.5% |
| Raft | 88.8 G | 87.6 G | 2.1% | 6.2% |
| RaftWithReconfigJointConsensus (`MaxReconfigs = 1`) | 400.0 G | 398.5 G | 0.7% | 4.0% |
| LedgerChaining | 23.0 G | 18.9 G | 18.7% | 18.7% |

"Generated code" is the `g` and `j` functions and their `AP` and `IX`;
"callbacks" is what they call in the engine for the same values (`jit_apply`,
`jit_eq`, `veq`, `fcn_index`, `jit_record`, `jit_quant`). Where a model has SYMMETRY,
it and the view's permutations take the rest (`vcmp`, `permute_*`,
`list_add`, `qsort`), and with #2103 the fingerprint and the engine's own
sets and functions. Removing all of the generated code and its callbacks
would give at most 3% on main and 10% with #2103 on the Raft models, and unboxing removes part
of it: a record or function the successor keeps is boxed again for its
state (`fcn_update`, `encode`, `value_hash`, `outside_hash`). LedgerChaining
is the one model with a larger share, and its hot callbacks are `fast_in`
(7%) and `fcn_update` (5%), which unboxing does not reach. Not built.

What moves these models is the engine's work per state, not the code
`-jit` writes: SYMMETRY first (#2103), then the fingerprint and the
state's values.
