"""-jit-check on the Replication models: no difference, and the same report as the engine's.

usage: jit_check_models.py ENGINE DIR

DIR is the directory of the models' specifications (standard-raft, pull-raft
and raft-and-fsync in it). Each model runs with -jit-check and one worker; it
must end with the verdict and the counts below, which the engine without
-jit gives (each model ends at a deadlock, as it is checked). Exit 1 if one
does not.
"""
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

# directory, module, exit status, states generated, distinct states
MODELS = [
    ("pull-raft", "PullRaft", 11, 311817, 105961),
    ("pull-raft", "PullRaftVariant2", 11, 344832, 120527),
    ("raft-and-fsync", "RaftFsync", 11, 498783, 164265),
    ("standard-raft", "Raft", 11, 244009, 86097),
    ("standard-raft", "RaftWithReconfigJointConsensus", 11, 280147, 115859),
]


def main():
    engine = shlex.split(sys.argv[1])
    engine[0] = os.path.abspath(engine[0])
    root = Path(sys.argv[2])
    failed = 0
    for directory, module, status, generated, distinct in MODELS:
        with tempfile.TemporaryDirectory() as d:
            shutil.copytree(root / directory, d, dirs_exist_ok=True)
            p = subprocess.run([*engine, "-jit-check", "-workers", "1", "-config", module + ".cfg", module],
                               cwd=d, capture_output=True, text=True, timeout=1800)
        m = re.search(r"^(\d+) states generated, (\d+) distinct states found", p.stdout, re.M)
        got = (p.returncode, int(m[1]), int(m[2])) if m else (p.returncode, None, None)
        ok = got == (status, generated, distinct) and "-jit-check: the generated code" not in p.stderr
        print("ok  " if ok else "FAIL", module, *got)
        if not ok: print(p.stderr[-2000:]), print("expected", status, generated, distinct)
        failed += not ok
    sys.exit(1 if failed else 0)


main()
