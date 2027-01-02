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
- A set or a sequence of records of several shapes (a protocol's messages) has the
  layout of an atom for each value seen, as an atom of strings has.
- A successor's constraints and invariants that read only variables its step left
  alone are not run again: the state the step is from passed them.
- A set or a sequence of records of several shapes (a protocol's messages) has the
  layout of an atom for each value seen, as an atom of strings has.
- A successor's constraints and invariants that read only variables its step left
  alone are not run again: the state the step is from passed them.
- On a variable that is a subset, `S \cup {...}` and `S \ {...}` set and clear
  bits in the successor's words, and `\E` and `\A` over `S \ T`, T a variable,
  run over S and test `\notin T`: the sets themselves are never made.
- The lowered actions are written as C, which cc builds in the background
  once the check has run 0.2 s (a short check builds nothing); each action
  runs as its code once it is loaded, and before that as its tree. A part
  the code does not write itself is the tree's, by a call back.
- What does not lower is the JIT's: once the check has run about twice as
  long as compiling would take, it compiles the checks, guards and actions
  of the engine's trees, the check going on meanwhile, in the workers too.
- What the packed search keeps to save work is held to 128 MiB all together,
  as the engine's table of successors outside the model is: the hashes of a
  value by its bits, which under SYMMETRY are a table for each permutation,
  and the results of evaluations it leaves to the engine. Past that a result
  is found again each time, and the counts are the same. The values it
  interns for those evaluations share the parts they have in common.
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
one is given up. `tests/jit_memory.py` runs a model of 8 symmetric values
in a small address space, and a history of records against the engine's peak
memory. Goal and progress:
[#1645](https://github.com/soasme/manyan/issues/1645).

### -jit-check

`manyan -jit-check` is `-jit` that also runs the engine's own functions,
and stops at the first difference, exit 255, naming the action, what
differs, both results and the state:

- each build is loaded at once, as `MANYAN_JIT_AFTER=0`, and the lowered
  code is built at the first state and waited for, so that every state
  runs it;
- where every action lowers, as `MANYAN_LAYOUT=compare`: each action's
  successors, in order, with their fingerprints and each constraint's and
  invariant's result (as the words say and as the values say), and Init's
  states, compared with the engine's, which is what the search goes on with;
- the JIT's code replaces a node's function with one that keeps the engine's
  beside it. A state's actions are run twice, by the engine's functions and
  by the code, and their successors, in order, with their fingerprints, are
  compared. A check the code took over (an invariant, a guard) outside an
  action is run by both and its values compared. An action that one of them
  leaves to the interpreter is not compared: the interpreter's is the answer;
- with `-workers` the JIT's code is compared in each worker, and a difference
  ends that worker, which the search then reports.

`MANYAN_LAYOUT_STATS=1` adds what it compared at the end. `make test-jit`
runs the suite with it, which must report what it does without, and
`tests/jit_check.py`, which plants a difference in the C of an action, a
guard and an invariant (`MANYAN_JIT_CC` names a compiler that edits the
source first) and expects the error. `make test-jit-models DIR=...` runs it
on the Replication models (DIR is their specifications directory), which
must end with the engine's verdicts and counts. To check a model on its own:

    manyan -jit-check -config Model.cfg Model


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
