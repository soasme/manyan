"""-memory on Linux, whatever /proc gives (#292): a kernel that counts
RssAnon per CPU can give 0 kB for a small process, which is a reading, not
an unreadable one. tests/proc.c reads a directory of our own for /proc.
Each case: the status and smaps_rollup there, and the exit status. The last
case's smaps_rollup grows past the budget as the search runs, RssAnon still
0: the check must stop (125).

usage: proc_memory.py SOURCE_DIR   (it builds tests/proc.c; Linux only)
"""
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

MODULE = "---- MODULE P ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n====\n"
SMALL = "---- MODULE Q ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\n====\n"
status = lambda kb: "Name:\tmanyan\nVmRSS:\t%d kB\nRssAnon:\t%d kB\n" % (kb, kb)
rollup = lambda kb: "Rss:\t%d kB\nPss_Anon:\t%d kB\nAnonymous:\t%d kB\n" % (kb, kb, kb)
CASES = [   # name, status, smaps_rollup, exit
    ("RssAnon 0 kB, smaps_rollup", status(0), rollup(1200), 0),
    ("RssAnon 0 kB alone", status(0), None, 0),
    ("RssAnon", status(5000), rollup(5000), 0),
    ("smaps_rollup alone", None, rollup(5000), 0),
    ("neither", None, None, 255),
]


def run(binary, proc, spec, args, timeout=60):
    return subprocess.run([str(binary), *args, spec], cwd=proc.parent, env=dict(os.environ, PROC_DIR=str(proc)),
                          capture_output=True, text=True, timeout=timeout)


def main():
    if not sys.platform.startswith("linux"):
        print("proc_memory.py: skipped, not Linux")
        return 0
    src = Path(sys.argv[1]).resolve()
    failed = 0
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        binary = tmp / "manyan-proc"
        subprocess.run(["cc", "-O1", "-w", str(src / "tests/proc.c"), str(src / "manyan-std.c"), str(src / "manyan-comp.c"), "-lm", "-lpthread", "-o", str(binary)], check=True)
        for name, text in (("P", MODULE), ("Q", SMALL)):
            (tmp / f"{name}.tla").write_text(text)
            (tmp / f"{name}.cfg").write_text("INIT Init\nNEXT Next\n")
        proc = tmp / "proc"
        for name, st, sm, want in CASES:
            proc.mkdir(exist_ok=True)
            for f, text in (("status", st), ("smaps_rollup", sm)):
                (proc / f).unlink(missing_ok=True)
                if text is not None:
                    (proc / f).write_text(text)
            r = run(binary, proc, "Q", ["-memory", "100M"])
            ok = r.returncode == want and (want != 255 or "cannot be kept on this system" in r.stderr)
            failed += not ok
            print("ok  " if ok else "FAIL", f"{name}: exit {r.returncode}, want {want}" + ("" if ok else "\n" + (r.stdout + r.stderr)[-600:]))
        # RssAnon stays 0; smaps_rollup grows past the budget as the search goes on
        (proc / "status").write_text(status(0))
        (proc / "smaps_rollup").write_text(rollup(1200))
        p = subprocess.Popen([str(binary), "-memory", "100M", "-timeout", "60", "P"], cwd=tmp, env=dict(os.environ, PROC_DIR=str(proc)),
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        time.sleep(2)
        (proc / "smaps_rollup").write_text(rollup(300000))
        out = p.communicate(timeout=90)[0]
        ok = p.returncode == 125
        failed += not ok
        print("ok  " if ok else "FAIL", f"RssAnon 0 kB, smaps_rollup past the budget: exit {p.returncode}, want 125" + ("" if ok else "\n" + out[-400:]))
    print(f"proc_memory.py: {len(CASES) + 1 - failed}/{len(CASES) + 1}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
