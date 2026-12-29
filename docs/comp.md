# -comp

`manyan -comp` compiles a check before it runs and checks with the compiled
code. Its report is the same as without it: every state count, verdict,
trace, exit code and printed value. It is opt-in, and pre-1.0: what it
compiles, and how, changes from release to release.

## What it does now

- Where every variable has a fixed layout ([layout.md](layout.md)), the
  search keeps packed states and runs the lowered actions and invariants on
  their words, as `MANYAN_LAYOUT=lower` does. A state or action the
  lowered code cannot take is the engine's, which reports what it reports
  without `-comp`.
- The JIT's code ([manual.md](manual.md), `-jit`) is built at once and
  waited for, rather than in the background once the check has run long.
- One worker only for the packed search; with `-workers`, `-simulate`,
  `-coordinator` or `-partitions` the check runs as without `-comp`.

manyan-comp.c builds the generated C with the system's C compiler (`cc`, or
`MANYAN_JIT_CC`) and loads it; manyan-comp.h is its interface. Without a
compiler, or where Manyan cannot fork (Windows without Cygwin,
WebAssembly), it warns and checks as without it.

## Testing

`make test-comp` runs the conformance suite with `-comp`, which must report
what the suite expects without it. Goal and progress:
[#1645](https://github.com/soasme/manyan/issues/1645).
