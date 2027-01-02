"""-length N on the explicit search (docs/manual.md: Bounded search).

usage: length.py MANYAN

A counter that violates its invariant at step 5: with -length 3 or 4 the search
passes and says it was bounded, with -length 5 or more it finds the violation and
its shortest behavior, in the search, with -workers, -jit and -comp. A branching
model is found at its shortest depth. A deadlock N steps from an initial state is
not found (its steps are not taken); one a step earlier is. -length 0 is refused.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

ENGINES = [[], ["-workers", "2"], ["-jit"], ["-comp"], ["-workers", "2", "-jit"]]
MODELS = {
    "Counter": ("VARIABLE\n  \\* @type: Int;\n  n\nInit == n = 0\nNext == n' = n + 1\nInv == n < 5\n", "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
    # 0 -> 1 or 2 -> 3 -> 4 -> 5 -> 0: the violation at 5 is 4 steps away, by two paths
    "Diamond": ("VARIABLE s\nInit == s = 0\nNext == \\/ s = 0 /\\ s' \\in {1, 2}\n        \\/ s \\in {1, 2} /\\ s' = 3\n"
                "        \\/ s = 3 /\\ s' = 4\n        \\/ s = 4 /\\ s' = 5\n        \\/ s = 5 /\\ s' = 0\nInv == s # 5\n", "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
    # 300 successors of each state, and a counter: 1 + 300 + 300 + 300 states within 3 steps, whatever the engine and TLC
    "Wide": ("VARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x' \\in 0..299 /\\ y' = y + 1\n", "INIT Init\nNEXT Next\n"),
    # stops at 3: a deadlock 3 steps from the initial state
    "Stops": ("VARIABLE n\nInit == n = 0\nNext == n < 3 /\\ n' = n + 1\n", "INIT Init\nNEXT Next\n"),
}


def check(cond, what):
    if not cond:
        sys.exit(f"length.py: FAILED: {what}")


def run(manyan, directory, model, *args):
    p = subprocess.run([manyan, *args, "-config", f"{model}.cfg", model], cwd=directory, capture_output=True, text=True, timeout=300)
    return p.returncode, p.stdout, p.stderr


def main():
    manyan = str(Path(sys.argv[1]).resolve())
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        for name, (body, cfg) in MODELS.items():
            (d / f"{name}.tla").write_text(f"---- MODULE {name} ----\nEXTENDS Naturals, Sequences, TLC\n{body}====\n")
            (d / f"{name}.cfg").write_text(cfg)
        for engine in ENGINES:
            tag = " ".join(engine) or "the search"
            code, out, _ = run(manyan, d, "Counter", *engine)
            check(code == 12 and "State 6:" in out, f"{tag}: no bound finds the violation at step 5: {code}\n{out}")
            for n in (3, 4):
                code, out, err = run(manyan, d, "Counter", *engine, "-length", str(n))
                check(code == 0, f"{tag} -length {n}: exit {code}, not 0:\n{out}{err}")
                check(f"No error has been found in the bounded search: behaviors of up to {n} steps." in out, f"{tag} -length {n}: no bounded summary:\n{out}")
                check(not re.search(r"No error has been found(?! in the bounded)", out), f"{tag} -length {n}: a pass that does not say bounded:\n{out}")
            for n in (5, 6, 100):
                code, out, err = run(manyan, d, "Counter", *engine, "-length", str(n))
                check(code == 12 and "Invariant Inv is violated." in out and "State 6:" in out and "State 7:" not in out,
                      f"{tag} -length {n}: exit {code}, not the violation at step 5:\n{out}{err}")
                check("bounded" not in out, f"{tag} -length {n}: a violation is not a bounded pass:\n{out}")
            # the shortest behavior, by either path, of a state reached by two
            code, out, _ = run(manyan, d, "Diamond", *engine, "-length", "3")
            check(code == 0 and "bounded" in out, f"{tag}: Diamond -length 3 is a bounded pass: {code}\n{out}")
            code, out, _ = run(manyan, d, "Diamond", *engine, "-length", "4")
            check(code == 12 and "State 5:" in out and "State 6:" not in out, f"{tag}: Diamond -length 4 finds it in 4 steps: {code}\n{out}")
            code, out, _ = run(manyan, d, "Wide", *engine, "-length", "3")
            check(code == 0 and "180301 states generated, 601 distinct states found" in out and "The depth of the complete state graph search is 3." in out,
                  f"{tag}: Wide -length 3 visits 601 states: {code}\n{out}")
            # a deadlock is a state whose steps were taken: the bound stops before those of the last
            code, out, _ = run(manyan, d, "Stops", *engine, "-length", "3")
            check(code == 0 and "bounded" in out, f"{tag}: Stops -length 3 is no deadlock: {code}\n{out}")
            code, out, _ = run(manyan, d, "Stops", *engine, "-length", "4")
            check(code == 11 and "Deadlock reached." in out, f"{tag}: Stops -length 4 deadlocks at step 3: {code}\n{out}")
            code, out, _ = run(manyan, d, "Stops", *engine)
            check(code == 11, f"{tag}: Stops deadlocks: {code}")
        code, out, err = run(manyan, d, "Counter", "-length", "0")
        check(code == 255 and "-length 0" in err and "Model checking" not in out, f"-length 0 is refused: {code}\n{out}{err}")
        code, out, err = run(manyan, d, "Counter", "-length", "-1")
        check(code != 0 and "Model checking" not in out, f"-length -1 is refused: {code}\n{out}{err}")
        # -symbolic keeps its meaning and its summary
        code, out, _ = run(manyan, d, "Counter", "-symbolic", "-length", "3")
        check(code == 0 and "No error has been found in behaviors of up to 3 steps." in out, f"-symbolic -length 3: {code}\n{out}")

    print("length.py: passed")


if __name__ == "__main__":
    main()
