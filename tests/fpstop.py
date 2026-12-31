"""-fpstop (docs/manual.md): a check whose fingerprint set fills stops, and
one whose set does not is as without it.

usage: fpstop.py MANYAN
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

SPEC = """---- MODULE Grid ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == \\/ x < 1000 /\\ x' = x + 1 /\\ y' = y
        \\/ y < 1000 /\\ y' = y + 1 /\\ x' = x
====
"""
STATES = 1001 * 1001
# seven counters to 7: level sizes on a bell curve, 2097152 states
CUBE = """---- MODULE Cube ----
EXTENDS Naturals
VARIABLES c
Init == c = [i \\in 1..7 |-> 0]
Next == \\E i \\in 1..7 : c[i] < 7 /\\ c' = [c EXCEPT ![i] = @ + 1]
====
"""
FULL = r"The fingerprint set is full: -fpmem holds (\d+) states, at ([\d.]+) bytes a state\."


def check(cond, what):
    if not cond:
        sys.exit(f"fpstop.py: FAILED: {what}")


def main():
    manyan = str(Path(sys.argv[1]).resolve())
    # a test-state-base build's: it says where it numbers from, so that a run that did not is seen;
    # only on Linux does a search number its states from there (big_search)
    based = os.environ.get("FPSTOP_STATE_BASE") and sys.platform == "linux"
    if based:
        os.environ["MANYAN_SAY_STATE_BASE"] = "1"
    with tempfile.TemporaryDirectory() as d:
        Path(d, "Grid.tla").write_text(SPEC)
        Path(d, "Grid.cfg").write_text("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n")

        def run(*args):
            model = [] if args and args[-1] == "Cube" else ["Grid"]
            p = subprocess.run([manyan, *args, *model], cwd=d, capture_output=True, text=True, timeout=600)
            return p.returncode, p.stdout + p.stderr

        for workers in "1", "4":
            status, out = run("-workers", workers, "-metadir", "m", "-fpmem", str(2 << 20), "-fpstop")
            said = re.search(FULL, out)
            check(status == 123 and said, f"-workers {workers}: exit {status}:\n{out[-2000:]}")
            check(not based or "states number from 4294967296" in out, f"-workers {workers}: numbered from 0:\n{out[:2000]}")
            held, each = int(said[1]), float(said[2])
            check(2 << 14 <= held < STATES and each == 10, f"-workers {workers}: {held} states at {each} bytes")
            check(f"{held} distinct states found" in out, f"-workers {workers}: no counts:\n{out[-2000:]}")
            # the checkpoint written before the set filled, and nothing else: go on with more room
            left = [p for p in Path(d, "m").rglob("*") if p.is_file()]
            check([p.name for p in left] == ["checkpoint"], f"-workers {workers}: left {left}")
            resumed, more = run("-workers", workers, "-metadir", "m", "-fpmem", str(64 << 20), "-fpstop", "-recover", str(left[0].parent))
            found = re.search(r"Recovery completed\. (\d+) states examined", more)
            check(resumed == 0 and found and held // 2 < int(found[1]), f"-workers {workers}: resumed: {resumed}:\n{more[-2000:]}")
            plain = run("-workers", workers, "-metadir", "m2", "-fpmem", str(64 << 20))[1]
            same = lambda t: re.findall(r"^\d+ states generated.*|^The depth.*", t, re.M)
            check(same(more) == same(plain), f"-workers {workers}: resumed: {same(more)}, not {same(plain)}")
            shutil.rmtree(Path(d, "m"))
        status, out = run("-metadir", "m", "-fpmem", str(64 << 20), "-fpstop")
        check(status == 0 and f"{STATES} distinct states found" in out, f"under the budget: exit {status}:\n{out[-2000:]}")
        said = re.search(r"the fingerprint set held (\d+) states, at ([\d.]+) bytes a state", out)
        check(said and int(said[1]) == STATES and float(said[2]) == 8.8, f"under the budget: no size:\n{out[-2000:]}")
        plain = run("-metadir", "m", "-fpmem", str(64 << 20))[1]
        same = lambda t: re.findall(r"^\d+ states generated.*|^The depth.*|^  (?:calculated|based on).*", t, re.M)
        check(same(out) == same(plain), f"under the budget: not as without -fpstop: {same(out)}, {same(plain)}")
        # -fpwidth: its further bits are in the set's bytes, and stop as it does
        status, out = run("-metadir", "m", "-fpmem", str(64 << 20), "-fpstop", "-fpwidth", "128")
        wide = re.search(r"the fingerprint set held (\d+) states, at ([\d.]+) bytes a state", out)
        # the same states; the collision estimates are smaller, by the further bits (#1662)
        counts = lambda t: re.findall(r"^\d+ states generated.*|^The depth.*", t, re.M)
        estimate = lambda t: float(re.search(r"calculated \(optimistic\):  val = (\S+)", t)[1])
        check(status == 0 and counts(out) == counts(plain) and estimate(out) < estimate(plain) * 1e-15, f"-fpwidth: exit {status}:\n{out[-2000:]}")
        check(wide and float(wide[2]) >= 24, f"-fpwidth: size {wide and wide[2]}")   # a slot's 8 bytes, 8 of its fingerprint, 8 more
        status, out = run("-metadir", "m2", "-fpmem", str(2 << 20), "-fpstop", "-fpwidth", "128")
        full = re.search(FULL, out)
        check(status == 123 and full, f"-fpwidth, over the budget: exit {status}:\n{out[-2000:]}")
        check(int(full[1]) * float(full[2]) <= 2 << 20, f"-fpwidth, past the budget: {full[0]}")
        left = [p for p in Path(d, "m2").rglob("*") if p.is_file()]
        check(not left, f"-fpwidth, over the budget: left {left}")
        Path(d, "Cube.tla").write_text(CUBE)
        Path(d, "Cube.cfg").write_text("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n")
        # stopped past the middle level, the projection is near; early, there is none
        for mem, projected in (15, True), (1, False):
            p = subprocess.run([manyan, "-workers", "1", "-metadir", "m", "-fpmem", str(mem << 20), "-fpstop", "Cube"], cwd=d,
                               capture_output=True, text=True)
            said = re.search(r"projection: about ([\d.e+]+) states in all", p.stderr)
            check(p.returncode == 123 and "level " in p.stderr and bool(said) == projected, f"-fpmem {mem}M: {p.returncode}:\n{p.stderr}")
            check(not said or 8 ** 7 / 2 <= float(said[1]) <= 8 ** 7 * 2, f"-fpmem {mem}M: {p.stderr}")
        # a set of 7-byte slots, filled and then recovered: the counts and the closest fingerprints, read back from the slots, as with none
        counts = lambda t: re.findall(r"^\d+ states generated.*|^The depth.*|^  (?:calculated|based on).*", t, re.M)
        shutil.rmtree(Path(d, "m"), ignore_errors=True)   # the runs above left their checkpoints
        status, out = run("-workers", "4", "-metadir", "m", "-fpmem", str(15 << 20), "-fpstop", "Cube")
        said = re.search(FULL, out)
        check(status == 123 and said and int(said[1]) == int((15 << 20) / 8.75) - 1 and float(said[2]) == 8.8, f"7-byte slots: {status}:\n{out[-2000:]}")
        left = [p for p in Path(d, "m").rglob("checkpoint")]
        check(len(left) == 1, f"7-byte slots, no checkpoint: {left}")
        status, out = run("-metadir", "m", "-fpmem", str(64 << 20), "-fpstop", "-recover", str(left[0].parent), "Cube")
        plain = run("-metadir", "m2", "-fpmem", str(64 << 20), "Cube")[1]
        check(status == 0 and counts(out) == counts(plain), f"7-byte slots, recovered: {status}: {counts(out)}, not {counts(plain)}")
        shutil.rmtree(Path(d, "m"), ignore_errors=True)
        # with workers, no state past the budget, though a level holds many
        for workers in "1", "4":
            status, out = run("-workers", workers, "-metadir", "m", "-fpmem", str(2 << 20), "-fpstop", "Cube")
            said = re.search(FULL, out)
            check(status == 123 and said and int(said[1]) == (2 << 20) // 10 - 1, f"-workers {workers}: past the budget: {out[-2000:]}")
            shutil.rmtree(Path(d, "m"), ignore_errors=True)
        # resumed with no more room: the check stops again, and the checkpoint stays
        run("-metadir", "m", "-fpmem", str(2 << 20), "-fpstop")
        left = [p for p in Path(d, "m").rglob("checkpoint")]
        check(len(left) == 1, f"no checkpoint: {left}")
        status, out = run("-metadir", "m", "-fpmem", str(2 << 20), "-fpstop", "-recover", str(left[0].parent))
        check(status == 123 and left[0].exists(), f"resumed too small: {status}, {left[0].exists()}:\n{out[-2000:]}")
        # resumed with less room than the checkpoint's states take: its counts (#1677)
        found = re.search(r"(\d+) states generated, (\d+) distinct states found", out)
        status, out = run("-metadir", "m", "-fpmem", str(1 << 20), "-fpstop", "-recover", str(left[0].parent))
        counts = re.search(r"(\d+) states generated, (\d+) distinct states found, (\d+) states left", out)
        depth = re.search(r"The depth of the complete state graph search is (\d+)", out)
        check(status == 123 and left[0].exists() and counts and int(counts[1]) > 0 and int(counts[2]) > (1 << 20) // 10
              and int(counts[3]) < int(counts[2]) and depth and int(depth[1]) > 0, f"resumed far too small: {status}:\n{out[-2000:]}")
        shutil.rmtree(Path(d, "m"))
        # -fpmem below the set's least still fills it, and stops (#1678)
        status, out = run("-metadir", "m", "-fpmem", "5", "-fpstop")
        said = re.search(FULL, out)
        check(status == 123 and said and int(said[1]) == (256 << 10) // 10 - 1, f"-fpmem 5: exit {status}:\n{out[-2000:]}")
        shutil.rmtree(Path(d, "m"), ignore_errors=True)
        if based and sys.platform == "linux":
            # a set of more states than an int counts, mapped and hardly touched; and no more than 2^30 with coverage, which counts them with one
            Path(d, "Tiny.tla").write_text("---- MODULE Tiny ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 100\n====\n")
            Path(d, "Tiny.cfg").write_text("INIT Init\nNEXT Next\n")
            for extra, room in ([], 1600000000), (["-workers", "4"], 1600000000), (["-coverage", "1"], (1 << 30) - 1):
                p = subprocess.run([manyan, "-metadir", "m", "-fpmem", "12000000000", "-fpstop", *extra, "Tiny"], cwd=d, capture_output=True, text=True)
                check(p.returncode == 0 and f"room for {room} states" in p.stderr, f"{extra} room: {p.returncode}:\n{p.stdout}{p.stderr}")
        # where states are asked for by fingerprint, as liveness's steps are, the table with their indexes
        Path(d, "Live.tla").write_text("---- MODULE Live ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n"
                                       "Next == x' = (x + 1) % 1000\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\n"
                                       "Back == []<>(x = 0)\n====\n")
        Path(d, "Live.cfg").write_text("SPECIFICATION Spec\nPROPERTY Back\n")
        p = subprocess.run([manyan, "-metadir", "m", "-fpstop", "Live"], cwd=d, capture_output=True, text=True)
        check(p.returncode == 0 and "1000 distinct states found" in p.stdout, f"liveness: {p.returncode}:\n{p.stdout}{p.stderr}")
        # a property that prints: the stop writes its checkpoint too, and -recover prints the rest (#1691)
        Path(d, "Says.tla").write_text("---- MODULE Says ----\nEXTENDS Naturals, TLC\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n"
                                       "Next == (x < 400 /\\ x' = x + 1 /\\ y' = y) \\/ (y < 400 /\\ y' = y + 1 /\\ x' = x)\n"
                                       "Spec == Init /\\ [][Next]_<<x, y>> /\\ WF_<<x, y>>(Next)\n"
                                       "Live == <>[](x >= 0 /\\ ((x + y) % 97 # 0 \\/ PrintT(<<x, y>>)))\n====\n")
        Path(d, "Says.cfg").write_text("SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n")

        def says(*args):
            p = subprocess.run([manyan, "-metadir", "m", "-fp", "0", *args, "Says"], cwd=d, capture_output=True, text=True, timeout=600)
            return p.returncode, set(re.findall(r"^<<.*", p.stdout, re.M)), re.findall(r"^\d+ states generated.*|^The depth.*", p.stdout, re.M), p.stdout

        status, printed, counts, out = says("-fpmem", str(64 << 20))
        check(status == 0 and printed, f"Says: exit {status}:\n{out[-2000:]}")
        shutil.rmtree(Path(d, "m"))
        status, before, _, out = says("-fpstop", "-fpmem", str(1 << 20))
        left = [p for p in Path(d, "m").rglob("checkpoint")]
        check(status == 123 and len(left) == 1, f"Says, over the budget: exit {status}, {left}:\n{out[-2000:]}")
        status, after, resumed, out = says("-fpstop", "-fpmem", str(64 << 20), "-recover", str(left[0].parent))
        check(status == 0 and resumed == counts and before | after == printed, f"Says, resumed: exit {status}, {resumed} not {counts}:\n{out[-2000:]}")
        shutil.rmtree(Path(d, "m"))
        # a violation: the same behavior with and without -fpstop
        Path(d, "Bad.tla").write_text("---- MODULE Bad ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n"
                                      "Next == x < 30 /\\ x' = x + 1 /\\ y' = y \\/ y < 30 /\\ y' = y + 1 /\\ x' = x\n"
                                      "Inv == x + y < 40\n====\n")
        Path(d, "Bad.cfg").write_text("INIT Init\nNEXT Next\nINVARIANT Inv\n")
        trace = lambda extra: re.sub(r"(?s).*?(Error: Invariant.*?states generated).*", r"\1", subprocess.run(
            [manyan, "-metadir", "m", *extra, "Bad"], cwd=d, capture_output=True, text=True).stdout)
        check(trace(["-fpstop"]) == trace([]), f"violation: {trace(['-fpstop'])}\n{trace([])}")
        status, out = run("-fpstop")
        check(status == 255 and "-fpstop takes -metadir" in out, f"no -metadir: exit {status}:\n{out}")
    print("fpstop.py: passed")


if __name__ == "__main__":
    main()
