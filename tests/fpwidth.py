"""-fpwidth (docs/manual.md), on a build that keeps 16 bits of a state's
fingerprint (MANYAN_FP_BITS), so that states collide.

usage: fpwidth.py MANYAN MANYAN_CUT
"""
import math
import re
import subprocess
import sys
import tempfile
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

N = 100000
# name: variables' definitions, and the configuration's further lines
SPECS = {
    # successors, all of one state
    "Steps": ("x = 0", "x = 0 /\\ x' \\in 1..N", ""),
    # initial states
    "Inits": ("x \\in 0..N", "UNCHANGED x", ""),
    # under a view and a property, which finds each step's successor again
    "Live": ("x = 0", "IF x < N THEN x' = x + 1 ELSE UNCHANGED x", "VIEW V\nPROPERTY Ends\n"),
}
# two states of 100001 share 16 bits for about one in five
KEPT = 2 ** 16 * (1 - math.exp(-(N + 1) / 2 ** 16))


def check(cond, what):
    if not cond:
        sys.exit(f"fpwidth.py: FAILED: {what}")


def run(manyan, d, name, *args):
    p = subprocess.run([manyan, *args, name], cwd=d, capture_output=True, text=True)
    out = p.stdout + p.stderr
    found = re.search(r"(\d+) distinct states found", out)
    check(p.returncode == 0 and found, f"{name} {args}: exit {p.returncode}:\n{out[-2000:]}")
    return int(found[1])


def main():
    manyan, cut = (str(Path(a).resolve()) for a in sys.argv[1:])
    with tempfile.TemporaryDirectory() as d:
        for name, (init, step, more) in SPECS.items():
            extra = "V == <<x>>\nEnds == <>(x = N)\n" if more else ""
            Path(d, f"{name}.tla").write_text(f"---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nN == {N}\n"
                                             f"Init == {init}\nNext == {step}\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\n{extra}====\n")
            Path(d, f"{name}.cfg").write_text(("SPECIFICATION Spec\n" if more else "INIT Init\nNEXT Next\n") + more + "CHECK_DEADLOCK FALSE\n")
        for name in "Steps", "Inits":
            for width in "64", "96", "128":
                got = run(manyan, d, name, "-fpwidth", width)
                check(got == N + 1, f"{name} -fpwidth {width}: {got} states")
            got = run(cut, d, name)
            check(abs(got - KEPT) < KEPT / 100, f"{name}, cut: {got} states, not about {KEPT:.0f}")
            for width in "96", "128":
                # with -metadir the older fingerprints are in runs of a file, equal ones among them
                for more in [], ["-metadir", "m", "-fpmem", "262144"]:
                    got = run(cut, d, name, "-fpwidth", width, *more)
                    check(got == N + 1, f"{name}, cut, -fpwidth {width} {more}: {got} states")
        # each further bit halves the estimate of a collision (#1662): TLC has
        # no -fpwidth, so this is its formula over 2^width
        Path(d, "Grid.tla").write_text("---- MODULE Grid ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n"
                                      "Next == \\/ x < 99 /\\ x' = x + 1 /\\ y' = y\n        \\/ y < 99 /\\ y' = y + 1 /\\ x' = x\n====\n")
        Path(d, "Grid.cfg").write_text("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n")
        for width in 64, 96, 128:
            out = subprocess.run([manyan, "-fpwidth", str(width), "Grid"], cwd=d, capture_output=True, text=True).stdout
            generated, distinct = map(int, re.search(r"^(\d+) states generated, (\d+) distinct", out, re.M).groups())
            said = float(re.search(r"calculated \(optimistic\):  val = (\S+)", out)[1])
            want = distinct * (generated - distinct) / 2.0 ** width
            check(abs(said - want) <= want * 0.06, f"-fpwidth {width}: {said}, not {want:.2g}")
            check("based on the actual" not in out, out)   # too small to show, as at 64 bits
        got = run(cut, d, "Live", "-fpwidth", "128")
        check(got == N + 1, f"Live, cut, -fpwidth 128: {got} states")
        for bad in "65", "x":
            p = subprocess.run([manyan, "-fpwidth", bad, "Steps"], cwd=d, capture_output=True, text=True)
            check(p.returncode == 255 and "-fpwidth takes 64, 96 or 128" in p.stderr, f"-fpwidth {bad}: {p.returncode} {p.stderr}")
        p = subprocess.run([manyan, "-fpwidth", "128", "-dfid", "5", "Steps"], cwd=d, capture_output=True, text=True)
        check(p.returncode == 255 and "-fpwidth is not for" in p.stderr, f"-dfid: {p.returncode} {p.stderr}")
    print("fpwidth.py: passed")


if __name__ == "__main__":
    main()
