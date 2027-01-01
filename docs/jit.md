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

## Tried: one function per state for all actions (no gain)

The idea: fuse the actions' generated functions into one function per
state, which reads each variable once, shares guards between actions, and
fingerprints each successor from the variables it changed. Measured, not
built, because what it could touch is small where it is clear and flat
where it is not. Share of the instructions run (cachegrind and callgrind,
one worker, `-jit` with `MANYAN_JIT_AFTER=0`, the first 16 levels, 9 for
RaftWithReconfigJointConsensus) on the Replication models of the arena, with
[#2103](https://github.com/soasme/manyan/pull/2103)'s head:

| model | `fast_expand` with its actions' code | its own part, and `fast_emit`'s | `fingerprint` | of it `least_permutation` |
|---|---|---|---|---|
| Raft | 23% | 0.6% | 67% | 62% |
| PullRaft | 30% | 1.0% | 58% | 48% |
| PullRaftVariant2 | 25% | 0.8% | 64% | 56% |
| RaftFsync | 22% | 0.9% | 68% | 61% |
| RaftWithReconfigJointConsensus | 14% | 0.3% | 76% | 74% |
| LedgerChaining | 41% | 6.2% | 1.6% | 0% |

- The step's dispatch, a guard test and a call for each action, is the
  column "its own part": under 1% of five models, 6% of the one without a
  `VIEW` or `SYMMETRY`, and not all of that can go, as the successors still
  are copied out and looked up.
- The fingerprint of a successor already hashes only the variables that
  changed: a variable the action left alone is the same value as its state's,
  and its hash, and its hashes under each permutation, are kept. Where it is
  cheap (LedgerChaining) it is 1.6%. Where it is dear, the cost is
  `least_permutation`, which the `VIEW` of five of the six makes
  rebuild the state for each permutation: half of the run after #2103, a
  different problem from this one.
- The seen-table slots of a state's successors are already prefetched
  together, in `fast_expand`.
- What is left is sharing what the actions compute: 14% to 41% of a run is
  all they cost, in code with no hot spot (`fast_in`, `AP`, `fcn_update`,
  `force`, each a few percent). That asks for common subexpressions between
  the trees of different actions, and for their order and errors to hold;
  it is not attempted.

