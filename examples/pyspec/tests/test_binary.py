"""A spec built into one executable finds what a check in Python does: the ports of SMALL,
or every port with PYSPEC_BINARIES set, as the pyspec workflow's weekly run sets it."""

import os
import platform
import shutil
import subprocess
from pathlib import Path

import pytest

import manyan

from manyan_pyspec import model_of
from manyan_pyspec import binary as binary_module
from manyan_pyspec.binary import FLAGS, HEADERS, compiled, executable, program
from test_ports import GRAPHED, PORTS, RUN, SPECS, found

ONE = "DieHard/DieHard"
# Small models that between them reach what a binary writes back as C: violations of safety
# and of liveness, SYMMETRY, VIEW, ALIAS, replacements, instances, fairness, CASE, recursion
# and constants that are operators.
SMALL = [ONE, "SimplifiedFastPaxos/Paxos", "Paxos/MCVoting", "allocator/AllocatorRefinement",
         "transaction_commit/2PCwithBTM", "TwoPhase/MCTwoPhase", "YoYo/MCYoYoPruning", "ewd840/EWD840",
         "braf/BufferedRandomAccessFile", "FiniteMonotonic/MCDistributedReplicatedLog"]


@pytest.fixture(scope="module")
def binary(tmp_path_factory) -> Path:
    directory, name, _ = PORTS[ONE]
    out = tmp_path_factory.mktemp("binary") / "spec"
    executable(program(*model_of(SPECS / directory, name)), out)
    return out


@pytest.mark.parametrize("key", RUN if os.environ.get("PYSPEC_BINARIES") else SMALL)
def test_binary_finds_what_python_does(key):
    directory, name, _ = PORTS[key]
    states = found("port", SPECS / directory, name, graph=False)["distinct"]
    graph = states <= GRAPHED
    port = found("port", SPECS / directory, name, graph)
    assert found("binary", SPECS / directory, name, graph) == port
    assert not graph or port["graph"]


def test_loads_neither_manyan_nor_python(binary):
    if platform.system() == "Darwin":   # libSystem stays dynamic
        listed = subprocess.run(["otool", "-L", binary], capture_output=True, text=True, check=True).stdout
        assert [line.split()[0] for line in listed.splitlines()[1:]] == ["/usr/lib/libSystem.B.dylib"]
    else:
        assert "not a dynamic executable" in subprocess.run(["ldd", binary], capture_output=True, text=True).stderr


def test_runs_where_there_is_nothing_else(binary, tmp_path):
    """In a root directory that holds only the executable: no Python, no library."""
    if platform.system() != "Linux" or subprocess.run(["sudo", "-n", "true"], capture_output=True).returncode:
        pytest.skip("needs Linux and sudo, for chroot")
    shutil.copy(binary, tmp_path / "spec")
    ran = subprocess.run(["sudo", "-n", "chroot", f"--userspec={os.getuid()}:{os.getgid()}", tmp_path, "/spec",
                          "-noGenerateSpecTE"], capture_output=True, text=True)
    assert ran.returncode == 12, ran.stdout + ran.stderr   # DieHard's jugs do reach 4 gallons
    assert "Invariant NotSolved is violated" in ran.stdout


def test_a_changed_source_is_compiled_again(tmp_path, monkeypatch):
    monkeypatch.setenv("XDG_CACHE_HOME", str(tmp_path / "cache"))
    source = tmp_path / "manyan.c"
    for name in HEADERS:
        (tmp_path / name).write_text("\n")
    source.write_text("int a = 1;\n")
    compiler = os.environ.get("CC", "cc")
    first = compiled(source, compiler, ["-O2"])
    made = first.stat().st_mtime_ns
    assert compiled(source, compiler, ["-O2"]) == first and first.stat().st_mtime_ns == made
    source.write_text("int a = 2;\n")   # one byte
    second = compiled(source, compiler, ["-O2"])
    assert second != first and second.read_bytes() != first.read_bytes()
    (tmp_path / "manyan.h").write_text("/* changed */\n")
    assert compiled(source, compiler, ["-O2"]) not in (first, second)
    assert compiled(source, compiler, ["-O1"]) not in (first, second)


def test_links_the_wheels_library(tmp_path, monkeypatch):
    """With no sources to compile, a build links the libmanyan.a beside the manyan package."""
    root, wheel = Path(__file__).resolve().parents[3], tmp_path / "manyan"
    wheel.mkdir()
    compiler = os.environ.get("CC", "cc")
    objects = [compiled(root / "manyan-cli.c", compiler, [*FLAGS, "-Dmain=manyan_main"]), compiled(root / "manyan.c", compiler, FLAGS), compiled(root / "manyan-std.c", compiler, FLAGS), compiled(root / "manyan-comp.c", compiler, FLAGS)]
    subprocess.run(["ar", "rcs", wheel / "libmanyan.a", *objects], check=True)
    for name in HEADERS:
        shutil.copy(root / name, wheel)
    c = program(*model_of(SPECS / "DieHard", "DieHard"))
    monkeypatch.delenv("MANYAN_SRC", raising=False)
    monkeypatch.setattr(binary_module, "__file__", str(tmp_path / "a/b/c/binary.py"))
    monkeypatch.setattr(manyan, "__file__", str(wheel / "__init__.py"))
    executable(c, tmp_path / "spec")
    assert subprocess.run([tmp_path / "spec"], capture_output=True).returncode == 12
