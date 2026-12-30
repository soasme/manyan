"""spec_runner.workers runs as many at once as half the memory allows: the
machine's, or less where the cgroup's limit is less (#1937).

usage: workers_runner.py
"""
import sys
import tempfile
from pathlib import Path

import spec_runner
import tmpdirs  # noqa: E402,F401  (#1744)


def limit(files, lines):
    """cgroup_limit of a cgroup tree with files, for a process in lines."""
    with tempfile.TemporaryDirectory() as d:
        for name, text in files.items():
            path = Path(d) / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text + "\n")
        own = Path(d) / "own"
        own.write_text(lines + "\n")
        return spec_runner.cgroup_limit(own, d)


G = 1 << 30
checks = {
    "v2, its own": (limit({"a/b/memory.max": str(4 * G)}, "0::/a/b"), 4 * G),
    "v2, one above": (limit({"a/memory.max": str(2 * G), "a/b/memory.max": "max"}, "0::/a/b"), 2 * G),
    "v2, a container's root": (limit({"memory.max": str(G)}, "0::/"), G),
    "v2, none": (limit({"a/memory.max": "max"}, "0::/a"), None),
    "v1": (limit({"memory/a/memory.limit_in_bytes": str(3 * G)}, "5:memory:/a\n4:cpu,cpuacct:/a"), 3 * G),
    "no cgroup file": (spec_runner.cgroup_limit("/nonexistent/cgroup"), None),
    "4 GB allows two runs of 1000 MB": (spec_runner.workers(1000, limit=lambda: 4 * G), 2),
    "a tiny limit still runs one": (spec_runner.workers(1000, limit=lambda: G >> 2), 1),
    "no limit is the machine's": (spec_runner.workers(1, limit=lambda: None), 8),
}
failed = [f"{name}: {got}, not {want}" for name, (got, want) in checks.items() if got != want]
if failed:
    sys.exit("workers_runner.py: FAILED:\n" + "\n".join(failed))
print("workers_runner.py: passed")
