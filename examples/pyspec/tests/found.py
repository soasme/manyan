"""One check in a process of its own, which a crash or a timeout cannot take the tests
down with: `found.py port DIR NAME DUMP`, `found.py binary DIR NAME DUMP`, which builds the port
into an executable and runs that, or `found.py original TLA CFG DUMP`, DUMP a file for the
state graph or "", and print as JSON all it found but where, as the locations are each
source's own."""

import hashlib
import json
import re
import resource
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import conftest  # noqa: E402, F401  (this repository's manyan)
import manyan

from manyan_pyspec import check_model, model_of
from manyan_pyspec.binary import executable, program
from manyan_pyspec.__main__ import show


def graph_of(dump: str) -> str:
    """A dot dump with each node's id, a fingerprint that depends on the order strings were
    seen in, written as its state's hash, and each state's variables in one order: which order TLC
    prints them in depends on the names read before, as a proof module's."""
    dump = re.sub(r'"/\\\\ (?:\\.|[^"\\])*"', lambda m: '"' + "\\n".join(sorted(m[0][1:-1].split("\\n"))) + '"', dump)
    node = re.compile(r'^(-?\d+) \[label=("(?:\\.|[^"\\])*")', re.M)
    # hashed, as a state can be long and has many edges
    states = {m[1]: hashlib.sha256(m[2].encode()).hexdigest() for m in node.finditer(dump)}
    # a rank line lists a level's ids, in an order the steps already give
    return "\n".join(sorted(re.sub(r"(?<![\w\\])-?\d{4,}(?!\w)", lambda m: states.get(m[0], m[0]), line)
                            for line in dump.splitlines() if not line.startswith("{rank")))


# A dump of a model gone wrong can have no end: no file grows past this.
LARGEST = 1 << 29
MEMORY = 1500 << 20
# A port whose states end only for its VIEW has a bound of its own, checked as an invariant
# too: a front end that loses the VIEW fails at once, not after the memory or the time.
BOUNDS = {"MCDistributedReplicatedLog": [r"\A s \in Servers : Len(cLogs[s]) <= 3"]}

# Originals that read environment variables, through IOUtils, which -allow-io lets them
READS_ENVIRONMENT = {"TestGraphs"}


def built(directory: Path, name: str, graph: str) -> manyan.Run:
    """What check_model finds, by an executable of the port."""
    with tempfile.TemporaryDirectory() as scratch:
        binary = Path(scratch) / "spec"
        executable(program(*model_of(directory, name)), binary)
        setattr(manyan, "find_manyan_bin", lambda: str(binary))
        dump = ["-dump", "dot,actionlabels", f"{graph}.dot"] if graph else []
        bounds = [a for bound in BOUNDS.get(name, []) for a in ("-inv", bound)]
        run = manyan.run(["-noGenerateSpecTE", "-memory", f"{MEMORY >> 20}M", *bounds, *dump], cwd=scratch)
        if graph:
            Path(f"{graph}.dot").rename(graph)
        return run


def named(violated: str) -> str:
    """A violated formula is named by where it is, which is each source's own."""
    if violated.startswith("__DebuggerExpr__"):
        return "the bound of BOUNDS in found.py: was the VIEW lost?"
    return re.sub(r"line .* of module (\w+)", r"a formula of \1", violated)


def main(kind: str, first: str, second: str, graph: str) -> None:
    resource.setrlimit(resource.RLIMIT_FSIZE, (LARGEST, LARGEST))
    dump = Path(graph) if graph else None
    options: dict = {"no_te_spec": 1, "memory": MEMORY} | ({"dump": graph, "dump_actions": 1} if graph else {})
    if kind == "port":
        run = check_model(Path(first), second, invariants=BOUNDS.get(second), **options)
    elif kind == "binary":
        run = built(Path(first).resolve(), second, graph)
    else:
        if Path(second).stem in READS_ENVIRONMENT:
            options["allow_io"] = 1
        run = manyan.check(Path(first), config=second, **options)
    r = run.result
    assert r is not None, run.output
    if dump:
        assert dump.stat().st_size < LARGEST, "the state graph was cut short"
    print(json.dumps({
        "graph": hashlib.sha256(graph_of(dump.read_text()).encode()).hexdigest() if dump else None,
        "status": run.status, "error": run.error if run.status not in (0, 12, 13) else None,
        "violated": [named(v) for v in r.violated],
        # PrintT's tuples and strings: all that a model of assumptions alone has to say
        "printed": [line for line in run.output.splitlines() if line.startswith(("<<", '"'))],
        "generated": r.generated, "distinct": r.distinct, "depth": r.depth, "loop": r.loop,
        "states": [{k: show(v) for k, v in state.items()} for state in r.states],
        "steps": [[a["name"], {k: show(v) for k, v in a.get("context", {}).items()}] for a in r.actions],
    }))


if __name__ == "__main__":
    main(*sys.argv[1:])
