"""One check in a process of its own, which a crash or a timeout cannot take the tests
down with: `found.py port DIR NAME` or `found.py original TLA CFG`, and print as JSON all
it found but where, as the locations are each source's own."""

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

from manyan_pyspec import check_model
from manyan_pyspec.__main__ import show


def graph_of(dump: str) -> str:
    """A dot dump with each node's id, a fingerprint that depends on the order strings were
    seen in, written as its state, and each state's variables in one order: which order TLC
    prints them in depends on the names read before, as a proof module's."""
    dump = re.sub(r'"/\\\\ (?:\\.|[^"\\])*"', lambda m: '"' + "\\n".join(sorted(m[0][1:-1].split("\\n"))) + '"', dump)
    node = re.compile(r'^(-?\d+) \[label=("(?:\\.|[^"\\])*")', re.M)
    states = {m[1]: m[2] for m in node.finditer(dump)}
    # a rank line lists a level's ids, in an order the steps already give
    return "\n".join(sorted(re.sub(r"(?<![\w\\])-?\d{4,}(?!\w)", lambda m: states.get(m[0], m[0]), line)
                            for line in dump.splitlines() if not line.startswith("{rank")))


# A dump of a model gone wrong can have no end: no file grows past this.
LARGEST = 1 << 29


def main(kind: str, first: str, second: str, graph: str) -> None:
    resource.setrlimit(resource.RLIMIT_FSIZE, (LARGEST, LARGEST))
    with tempfile.TemporaryDirectory() as scratch:
        report(kind, first, second, graph, Path(scratch) / "graph")


def report(kind: str, first: str, second: str, graph: str, dump: Path) -> None:
    options: dict = {"no_te_spec": 1} | ({"dump": str(dump), "dump_actions": 1} if graph == "graph" else {})
    if kind == "port":
        run = check_model(Path(first), second, **options)
    else:
        run = manyan.check(Path(first), config=second, **options)
    r = run.result
    assert r is not None, run.output
    print(json.dumps({
        "graph": hashlib.sha256(graph_of(dump.read_text()).encode()).hexdigest() if dump.exists() else None,
        "status": run.status, "error": run.error if run.status not in (0, 12, 13) else None,
        # a violated formula is named by where it is, which is each source's own
        "violated": [re.sub(r"line .* of module (\w+)", r"a formula of \1", v) for v in r.violated], "generated": r.generated, "distinct": r.distinct, "depth": r.depth, "loop": r.loop,
        "states": [{k: show(v) for k, v in state.items()} for state in r.states],
        "steps": [[a["name"], {k: show(v) for k, v in a.get("context", {}).items()}] for a in r.actions],
    }))


if __name__ == "__main__":
    main(*sys.argv[1:])
