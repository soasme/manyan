"""tmpdirs_runner.py: a test run that is stopped or killed leaves no temporary
directory behind (#1744): tmpdirs.py."""
import os
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

import tmpdirs  # noqa: F401  (#1744)

RUN = """import sys, tempfile, time
sys.path.insert(0, sys.argv[1])
import tmpdirs
open(tempfile.mkdtemp(prefix="manyan-meta-") + "/states", "w").close()
if sys.argv[2] == "stay":
    print("ready", flush=True)
    time.sleep(60)
"""


def start(root, how):
    child = subprocess.Popen([sys.executable, "-c", RUN, str(Path(__file__).resolve().parent), how],
                             env=dict(os.environ, TMPDIR=str(root)), stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    if how == "stay":
        assert child.stdout.readline() == "ready\n", "the run did not start"
    return child


def main():
    failed = 0
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)

        def check(what):
            nonlocal failed
            left = [p.name for p in root.iterdir()]
            print(("ok   " if not left else "FAIL ") + what + (f": left {left}" if left else ""))
            failed += bool(left)

        assert start(root, "end").wait(60) == 0
        check("a run that ends")
        for name in ("SIGINT", "SIGTERM", "SIGHUP"):
            child = start(root, "stay")
            child.send_signal(getattr(signal, name))
            child.wait(60)
            check(name)
        child = start(root, "stay")
        child.kill()
        child.wait(60)
        assert list(root.iterdir()), "a killed run removes nothing itself"
        start(root, "end").wait(60)
        check("SIGKILL, then the next run")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main() if os.name != "nt" else 0)
