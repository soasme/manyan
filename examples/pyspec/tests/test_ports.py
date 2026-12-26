"""Each port of a tlaplus/Examples model, against the original in Manyan's text front end:
the same verdict, violated property, state counts, depth, trace, and state graph: every
state and step, with its action, where there are at most GRAPHED states.

tests/originals holds some originals, which `make test-pyspec` checks. PYSPEC_EXAMPLES, a
checkout of tlaplus/Examples at REV, runs every port: `make test-pyspec-ports`. An original
that EXTENDS a library module, such as TLAPS, finds it in a directory of PYSPEC_LIBRARY."""

import ast
import json
import os
import shutil
import subprocess
import sys
import tempfile
from functools import cache
from pathlib import Path

import pytest
from cfg import stated_by_cfg, stated_by_model

from manyan_pyspec import models

REV = "ca168055339d5cbcee95b7eefcb97c1ee59f9914"
HERE = Path(__file__).resolve().parent
SPECS = HERE.parent / "specs"
VENDORED = HERE / "originals"
EXAMPLES = os.environ.get("PYSPEC_EXAMPLES")
ORIGINALS = Path(EXAMPLES).resolve() / "specifications" if EXAMPLES else VENDORED
GRAPHED = 100_000
# models whose manifest records one state of depth more than TLC finds, with one worker or four
DEEPER = {"EWD840", "PrisonerLightUnknown", "SpanTree", "kvstore", "ElevatorSafetySmall",
          "BufferedRandomAccessFile"}
# models whose manifest records other counts than TLC finds: VoteProof's are those of a SafeAt that
# is an operator, and the original's is a function, which TLC finds 27727 generated and depth 14 of
OTHERWISE = {name: {"depth"} for name in DEEPER} | {"VoteProof": {"generated", "depth"}}
# models whose original fails an invariant, so that its ALIAS draws the trace: both sides drawing
# nothing would agree too
DRAWN = {"SlidingPuzzles_anim", "Hanoi_anim"}
LIBRARIES = [Path(d).resolve() for d in os.environ.get("PYSPEC_LIBRARY", "").split(os.pathsep) if d]
RECORDED = {"success": 0, "safety failure": 12, "liveness failure": 13}

PORTS = {f"{file.parent.relative_to(SPECS)}/{name}": (file.parent.relative_to(SPECS), name, model)
         for file in sorted(SPECS.rglob("models.py")) for name, model in models(file).items()}
RUN = [key for key, (directory, name, _) in PORTS.items() if EXAMPLES or (VENDORED / directory / f"{name}.cfg").exists()]
# A shard is of every port: without the originals it would be of those in the tree only.
assert not os.environ.get("PYSPEC_SHARD") or len(RUN) == len(PORTS), "PYSPEC_SHARD needs PYSPEC_EXAMPLES"


def found(kind: str, first: Path, second: str, graph: bool = True) -> dict:
    # the dump's directory is this process's, which also lives when the check is killed
    with tempfile.TemporaryDirectory() as scratch:
        dump = str(Path(scratch) / "graph") if graph else ""
        ran = subprocess.run([sys.executable, str(HERE / "found.py"), kind, str(first), second, dump],
                             capture_output=True, text=True, timeout=600)
    assert ran.returncode == 0, ran.stderr
    return json.loads(ran.stdout)


def original(directory: Path, name: str, module: str, tmp: Path, edits=(), graph: bool = True) -> dict:
    """Check the original: a copy, so that nothing is written beside it, with `edits` made."""
    copy = tmp / "original"
    shutil.copytree(ORIGINALS / directory, copy)
    for library in LIBRARIES:
        for extra in library.glob("*.tla"):
            if not (copy / extra.name).exists():
                shutil.copy(extra, copy)
    for file, old, new in edits:
        replace(copy / file, old, new)
    return found("original", copy / f"{module}.tla", str(copy / f"{name}.cfg"), graph)


def replace(path: Path, old: str, new: str) -> None:
    text = path.read_text()
    assert text.count(old) == 1, f"{path.name} has {text.count(old)} of {old!r}"
    path.write_text(text.replace(old, new))


@cache
def manifest(top: str) -> dict:
    listed = json.loads((ORIGINALS / top / "manifest.json").read_text())
    return {model["path"]: model for module in listed["modules"] for model in module["models"]}


@pytest.mark.parametrize("key", RUN)
def test_port(key, tmp_path):
    directory, name, model = PORTS[key]
    module = ast.literal_eval(model["module"])
    assert stated_by_model(model) == stated_by_cfg((ORIGINALS / directory / f"{name}.cfg").read_text())
    recorded = manifest(directory.parts[0])[f"specifications/{key}.cfg"]
    states = recorded.get("distinctStates")
    if states is None:  # not recorded: count them before graphing them
        states = found("port", SPECS / directory, name, graph=False)["distinct"]
    graph = states <= GRAPHED
    port = found("port", SPECS / directory, name, graph)
    assert port == original(directory, name, module, tmp_path, graph=graph)
    assert not graph or port["graph"]
    assert name not in DRAWN or len(port["frames"]) == len(port["states"]) > 1, port["error"]
    assert port["status"] == RECORDED[recorded["result"]], port["error"]
    for field, count in (("distinctStates", "distinct"), ("totalStates", "generated"), ("stateDepth", "depth")):
        if field in recorded and recorded["result"] == "success" and count not in OTHERWISE.get(name, ()):
            assert port[count] == recorded[field], field


@pytest.mark.skipif(not EXAMPLES, reason="needs PYSPEC_EXAMPLES")
def test_vendored_originals_are_upstreams():
    for copy in [*VENDORED.rglob("*.tla"), *VENDORED.rglob("*.cfg"), *VENDORED.rglob("*.json")]:
        assert copy.read_bytes() == (ORIGINALS / copy.relative_to(VENDORED)).read_bytes(), copy


# DiningPhilosophers_anim states no invariant, so its ALIAS draws nothing: given one that
# fails once a philosopher eats, both sides must draw the same frames.
@pytest.mark.skipif(not EXAMPLES, reason="needs PYSPEC_EXAMPLES")
def test_a_drawing_of_a_trace(tmp_path):
    directory, name, model = PORTS["DiningPhilosophers/DiningPhilosophers_anim"]
    shutil.copytree(SPECS / directory, tmp_path / "port")
    replace(tmp_path / "port" / f"{name}.py", "def AnimAlias():",
            "def NobodyEats():\n    return all(not IsEating(p) for p in P)\n\n\ndef AnimAlias():")
    replace(tmp_path / "port" / "models.py", 'module="DiningPhilosophers_anim",',
            'module="DiningPhilosophers_anim", invariants=["NobodyEats"],')
    port = found("port", tmp_path / "port", name)
    assert port["status"] == 12 and len(port["frames"]) == len(port["states"]) > 1, port["error"]
    assert port == original(directory, name, ast.literal_eval(model["module"]), tmp_path, [
        (f"{name}.tla", "AnimAlias ==", "NobodyEats == \\A p \\in P : ~IsEating(p)\n\nAnimAlias =="),
        (f"{name}.cfg", "ALIAS", "INVARIANT NobodyEats\nALIAS")])


# The same mistake made in a port and in its original: both must find it, the same way.
# Each is (model, the port's edits, the original's edits, the status).
REFINEMENT = '"start" if pc[t] == "inc" else pc[t] for t in Threads})\n\n\ndef Refinement'
BROKEN = {
    "no canCommit": (
        "transaction_commit/TCommit",
        [("TCommit.py", "and canCommit()\n", "\n")],
        [("TCommit.tla", "/\\ canCommit\n", "\n")], 12),
    "no lock": (
        "SpecificationRefinement/good",
        [("good.py", "and AcquireLock(t)\n", "and unchanged(lock)\n"), ("good.py", "and ReleaseLock(t)\n", "and unchanged(lock)\n")],
        [("good.tla", "/\\ AcquireLock(t)", "/\\ UNCHANGED lock"), ("good.tla", "/\\ ReleaseLock(t)", "/\\ UNCHANGED lock")], 13),
    "substitution flipped": (
        "SpecificationRefinement/good",
        [("good.py", REFINEMENT, REFINEMENT.replace('"start" if', '"done" if'))],
        [("good.tla", 'IF pc[t] = "inc" THEN "start"', 'IF pc[t] = "inc" THEN "done"')], 13),
    "EXCEPT of the other field": (
        "SpecifyingSystems/AsynchronousInterface/Channel",
        [("Channel.py", '{**chan, "val": d, "rdy": 1 - prior}', '{**chan, "val": d, "ack": 1 - prior}')],
        [("Channel.tla", "!.rdy = 1 - @", "!.ack = 1 - @")], 0),
    "clock of eleven": (
        "SpecifyingSystems/HourClock/HourClock2",
        [("HourClock2.py", "(hr % 12) + 1", "(hr % 11) + 1")],
        [("HourClock2.tla", "(hr % 12) + 1", "(hr % 11) + 1")], 13),
    "queue's tail kept": (
        "SpecifyingSystems/FIFO/MCInnerFIFO",
        [("InnerFIFOInstanced.py", "and q_next == Tail(q) and", "and q_next == q and")],
        [("InnerFIFOInstanced.tla", "/\\ q' = Tail(q)", "/\\ q' = q")], 0),
}


@pytest.mark.parametrize("case", BROKEN)
def test_broken_alike(case, tmp_path):
    key, ours, theirs, status = BROKEN[case]
    directory, name, model = PORTS[key]
    module = ast.literal_eval(model["module"])
    shutil.copytree(SPECS / directory, tmp_path / "port")
    for file, old, new in ours:
        replace(tmp_path / "port" / file, old, new)
    port = found("port", tmp_path / "port", name)
    assert port["status"] == status, port["error"]
    assert port == original(directory, name, module, tmp_path, theirs)
    assert port != found("port", SPECS / directory, name), "the mistake changed nothing"
