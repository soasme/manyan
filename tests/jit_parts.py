"""-jit's code, when it is big, is built in parts that cc compiles at once.

usage: jit_parts.py ENGINE

A spec of many actions, each lowered, is run with the engine and with -jit
(its build waited for, its files kept). -jit must end with the engine's
counts, with every action compiled and the successors' fingerprint written
as code (each variable has few bits), and where the machine has two
processors the build must be of several parts, each a C file of its own,
none calling a function another defines but the library's own. -jit-check
must end with the engine's counts too. Exit 1 if a case fails.
"""
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

LABELS = 24


def spec():
    acts = "\n".join(
        f"A{l}(p) == /\\ pc[p] = {l} /\\ \\E k \\in 1..3 : v' = [v EXCEPT ![p] = (@ + k) % 4] /\\ pc' = [pc EXCEPT ![p] = {(l + 1) % LABELS}]"
        for l in range(LABELS))
    nxt = " \\/ ".join(f"A{l}(p)" for l in range(LABELS))
    return f"""---- MODULE parts ----
EXTENDS Naturals
VARIABLES pc, v
Init == pc = [p \\in 1..2 |-> 0] /\\ v = [p \\in 1..2 |-> 0]
{acts}
Next == \\E p \\in 1..2 : {nxt}
TypeOK == pc \\in [1..2 -> 0..{LABELS - 1}] /\\ v \\in [1..2 -> 0..3]
====
INIT Init
NEXT Next
INVARIANT TypeOK
"""


COUNTS = re.compile(r"^\d+ states generated, \d+ distinct states found, \d+ states left on queue\.$", re.M)
ACTION = re.compile(r"^layout action \d+: lowered and compiled, (\d+) ran, \d+ given up \(last at \d+\), (\d+) skipped$", re.M)


def run(engine, d, args, env):
    p = subprocess.run([*engine, *args, "-workers", "1", "-config", "parts.cfg", "parts"], cwd=d, capture_output=True, text=True,
                       timeout=600, env=dict(os.environ, **env))
    return p.returncode, p.stdout, p.stderr


def main():
    engine = [os.path.abspath(sys.argv[1])]
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        module, _, cfg = spec().partition("\n====\n")
        (d / "parts.tla").write_text(module + "\n====\n")
        (d / "parts.cfg").write_text(cfg)
        (d / "jit").mkdir()
        base = run(engine, d, [], {})
        env = {"TMPDIR": str(d / "jit"), "MANYAN_JIT_KEEP": "1", "MANYAN_COMP_WAIT": "1", "MANYAN_JIT_AFTER": "0", "MANYAN_LAYOUT_STATS": "1"}
        code, out, err = run(engine, d, ["-jit"], env)
        bad = []
        if code != base[0] or COUNTS.findall(out) != COUNTS.findall(base[1]) or not COUNTS.findall(out):
            bad.append(f"-jit ended with {code}, {COUNTS.findall(out)}; the engine with {base[0]}, {COUNTS.findall(base[1])}")
        actions = ACTION.findall(err)
        if len(actions) != 2 * LABELS:   # each action once for each p
            bad.append(f"{len(actions)} of {2 * LABELS} actions compiled")
        ran, skipped = sum(int(r) for r, _ in actions), sum(int(s) for _, s in actions)
        if skipped * 10 < ran * 9:   # each state has one label to each process: all but two of the 48 fail their first guard, an integer test
            bad.append(f"{skipped} of {ran} runs of an action skipped for its first guard")
        builds = sorted((d / "jit").glob("manyan-jit-*"))
        parts = sorted((sorted(b.glob("jit-*.c")) for b in builds), key=len)
        if not builds:
            bad.append("no build kept")
        elif (os.cpu_count() or 1) >= 2:
            if not parts or len(parts[-1]) < 2:
                bad.append(f"the build was not of several parts: {[len(p) for p in parts]}")
            else:
                defined = {}
                for f in parts[-1]:
                    for m in re.finditer(r"^(?!static )(?:int64_t|int|void) (\w+)\([^)]*\) \{", f.read_text(), re.M):
                        defined.setdefault(m.group(1), []).append(f.name)
                twice = [n for n, fs in defined.items() if len(fs) > 1]
                if twice:
                    bad.append(f"defined in two parts: {twice[:3]}")
        if parts and not any(re.search(r"^uint64_t fp_words\(", f.read_text(), re.M) for f in parts[-1]):
            bad.append("the build has no fingerprint of successors, though each variable has few bits")
        code, out, err = run(engine, d, ["-jit-check"], env)   # each successor's fingerprint, and each action's, compared with the engine's
        if code != base[0] or COUNTS.findall(out) != COUNTS.findall(base[1]):
            bad.append(f"-jit-check ended with {code}, {COUNTS.findall(out)}")
        for b in bad:
            print(f"jit_parts: {b}")
        print(f"jit_parts: {len(parts[-1]) if parts else 0} parts: {'ok' if not bad else 'failed'}")
        return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
