"""The state graphs of two checks are compared as found.graph_of writes them: the same graph
under other ids and orders is equal, one changed state or edge is not."""

import re

from found import graph_of
from manyan_pyspec import check_model
from test_ports import PORTS, SPECS

NODE = re.compile(r'^(-?\d+) \[label="', re.M)
EDGE = re.compile(r"^(-?\d+) -> (-?\d+)", re.M)


def test_graph_comparison(tmp_path):
    directory, name, _ = PORTS["DieHard/DieHard"]
    path = tmp_path / "graph"
    check_model(SPECS / directory, name, dump=str(path), dump_actions=1, no_te_spec=1)
    dump = path.read_text()
    ids = sorted(set(NODE.findall(dump)))
    assert len(ids) > 2

    # the same graph: every id another, the lines and each state's variables the other way round
    other = {i: str(10**12 + n) for n, i in enumerate(ids)}
    same = re.sub(r"(?<![\w\\])-?\d{4,}(?!\w)", lambda m: other.get(m[0], m[0]), dump)
    same = "\n".join(reversed(same.splitlines()))
    swapped = re.sub(r'label="(/\\\\ [^"]*?)\\n(/\\\\ [^"]*?)"', r'label="\2\\n\1"', same)
    assert swapped != same
    assert graph_of(swapped) == graph_of(dump)

    state = re.sub(r'(?m)^(-?\d+ \[label="[^\n]*?big = )\d', r"\g<1>9", dump, count=1)
    assert state != dump and graph_of(state) != graph_of(dump)

    first = EDGE.search(dump)
    assert first
    target = next(i for i in ids if i != first[2])
    edge = dump[:first.start(2)] + target + dump[first.end(2):]
    assert graph_of(edge) != graph_of(dump)
