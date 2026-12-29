#!/usr/bin/env python3
"""What nests deeper than the stack holds ends the check with TLC's
StackOverflowError, not by a signal. The stack is made small, so that the
inputs are.

Usage: too_deep.py MANYAN
"""

import os
import resource
import subprocess
import sys
import tempfile
import tmpdirs  # noqa: E402,F401  (#1744)

STACK = 2 << 20
N = 30000
MODULE = """---- MODULE M ----
EXTENDS Naturals, TLC, Sequences
{body}====
"""
# A module's body, the configuration and the options.
CASES = {
    "nested modules": ("---- MODULE N ----\n" * N + "====\n" * N, "", []),
    "a state's value": ('VARIABLE x\nInit == x = <<>>\nNext == x\' = <<x>>\nC == TLCGet("level") < %d\n' % N,
                        "INIT Init\nNEXT Next\nCONSTRAINT C\n", []),
    "a type annotation": ("VARIABLE\n  \\* @type: " + "Seq(" * N + "Int" + ")" * N + ";\n  x\n"
                          "Init == x = <<>>\nNext == x' = x\n", "INIT Init\nNEXT Next\n", ["-typecheck"]),
}


def small_stack():
    resource.setrlimit(resource.RLIMIT_STACK, (STACK, resource.getrlimit(resource.RLIMIT_STACK)[1]))


def main():
    manyan = os.path.abspath(sys.argv[1])
    failed = 0
    for name, (body, cfg, options) in CASES.items():
        with tempfile.TemporaryDirectory() as d:
            for file, text in [("M.tla", MODULE.format(body=body)), ("M.cfg", cfg)]:
                with open(os.path.join(d, file), "w") as f:
                    f.write(text)
            run = subprocess.run([manyan, "-noGenerateSpecTE", *options, "M.tla"], cwd=d, text=True,
                                 capture_output=True, timeout=300, preexec_fn=small_stack)
        if run.returncode != 255 or "StackOverflowError" not in run.stdout + run.stderr:
            failed += 1
            print(f"FAIL {name}: exit {run.returncode}\n{(run.stdout + run.stderr)[-600:]}")
    print(f"too deep                   {len(CASES) - failed}/{len(CASES)}")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
