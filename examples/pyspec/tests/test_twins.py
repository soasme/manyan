"""Each example and its twin in TLA+ text give the same verdict, counts and trace."""

from pathlib import Path

import manyan
import pytest

from manyan_pyspec import check

ROOT = Path(__file__).parent.parent


def found(run: manyan.Run) -> tuple:
    """All a check found but where: the locations are each source's own."""
    r = run.result
    assert r is not None, run.output
    steps = [(a["name"], a.get("context")) for a in r.actions]
    return run.status, r.violated, r.generated, r.distinct, r.depth, r.loop, r.states, steps


def python_spec(name: str) -> str:
    return (ROOT / "specs" / f"{name}.py").read_text()


def tla(name: str, tmp_path: Path, drop: str = "") -> manyan.Run:
    """Check the twin, a copy so that nothing is written beside it."""
    for suffix in ("tla", "cfg"):
        text = (ROOT / "tests" / "tla" / f"{name}.{suffix}").read_text()
        (tmp_path / f"{name}.{suffix}").write_text(text.replace(drop, "") if drop else text)
    return manyan.check(tmp_path / name, no_te_spec=1)


@pytest.mark.parametrize("name, status", [("counter", 0), ("mutex", 0), ("diehard", 12)])
def test_example(name, status, tmp_path):
    run = check(python_spec(name))
    assert run.status == status, run.output
    assert found(run) == found(tla(name, tmp_path))


def test_liveness_fails_without_fairness(tmp_path):
    run = check(python_spec("counter").replace("WF_vars(Next())", ""))
    # the .cfg names Spec, so the twin keeps it and drops its fairness
    twin = tla("counter", tmp_path, drop=r" /\ WF_<<x>>(Next)")
    assert run.status == 13, run.output
    assert found(run) == found(twin)


def test_mutex_fails_without_the_lock(tmp_path):
    run = check(python_spec("mutex").replace("not locked and ", ""))
    twin = tla("mutex", tmp_path, drop=r"~locked /\ ")
    assert run.status == 12, run.output
    assert found(run) == found(twin)
