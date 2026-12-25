"""Run against this repository's own Python package and library, as python/test_manyan.py does.

`make test-pyspec` sets MANYAN_LIB (libmanyan.so or .dylib) and MANYAN (the executable).
"""

import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path[:0] = [str(HERE), str(ROOT / "python")]

import manyan  # noqa: E402

setattr(manyan, "find_manyan_lib", lambda: os.environ["MANYAN_LIB"])
setattr(manyan, "find_manyan_bin", lambda: os.environ.get("MANYAN", str(ROOT / "manyan")))

SHARD = os.environ.get("PYSPEC_SHARD")
ran: set[str] = set()


def pytest_collection_modifyitems(items):
    """PYSPEC_SHARD=i/n runs every n-th test from the i-th, so n runs together run each once."""
    if SHARD:
        part, parts = map(int, SHARD.split("/"))
        assert 1 <= part <= parts, f"PYSPEC_SHARD={SHARD}"
        items[:] = items[part - 1::parts]


def pytest_runtest_logreport(report):
    if report.when == "call" and not report.skipped:
        ran.add(report.nodeid)


def pytest_sessionfinish(session):
    """A shard that runs fewer tests than it is given, or is given none, fails: no
    other shard runs the tests it skips."""
    if SHARD and not session.config.option.collectonly:
        given = [item.nodeid for item in getattr(session, "items", [])]
        missed = [name for name in given if name not in ran]
        print(f"\nPYSPEC_SHARD={SHARD}: ran {len(given) - len(missed)} of the {len(given)} tests given to it")
        if missed or not given:
            print("not run:", *missed, sep="\n  ")
            session.exitstatus = session.exitstatus or 1
