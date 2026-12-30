"""Test manyan -mcp, its Model Context Protocol server: each tool, on a spec
of a bounded queue, through one session over standard input and output.

usage: mcp.py MANYAN"""
import json
import subprocess
import sys
import tempfile
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

SPEC = """---- MODULE queue ----
EXTENDS Naturals, Sequences
VARIABLES q, sent, got
Init == q = <<>> /\\ sent = 0 /\\ got = {}
Send == Len(q) < 2 /\\ sent < 3 /\\ q' = Append(q, sent + 1) /\\ sent' = sent + 1 /\\ UNCHANGED got
Recv == q /= <<>> /\\ q' = Tail(q) /\\ got' = got \\cup {Head(q)} /\\ UNCHANGED sent
Next == Send \\/ Recv
====
"""

CALLS = [  # (tool, arguments, what its text holds)
    ("check", {"spec": "queue", "args": ["-deadlock"]}, "exit 0\n"),
    ("check", {"spec": "queue", "args": ["-inv", "sent < 3"]}, "exit 12\n"),
    ("validate_trace", {"spec": "queue", "trace": "trace.ndjson"}, "The trace's 3 states are a behavior"),
    ("generate_test", {"spec": "queue", "test": "got = {1, 2}"}, '"sent":2,"got":{"#set":[1,2]}'),
    ("explore", {"spec": "queue"}, '[{"id":0,"state":{"q":[],"sent":0,"got":{"#set":[]}}}]'),
    ("next_states", {"id": 0}, '[{"id":1,"action":"Send","state":{"q":[1],"sent":1,"got":{"#set":[]}}}]'),
    ("evaluate", {"id": 1, "expression": "<<Len(q), sent>>"}, "[1,1]"),
    ("evaluate", {"id": 1, "expression": "[p \\in (0..1) \\X {1} |-> p[1]]"}, '{"#map":[[[0,1],0],[[1,1],1]]}'),
    ("evaluate", {"id": 1, "expression": "[p \\in SUBSET {1} |-> 1]"}, '{"#map":[[{"#set":[]},1],[{"#set":[1]},1]]}'),
    ("evaluate", {"id": 1, "expression": "[p \\in [a : {1}] |-> 1]"}, '{"#map":[[{"a":1},1]]}'),
    ("evaluate", {"id": 1, "expression": "[p \\in Nat |-> 1]"}, '{"#tla":"[p \\\\in Nat |-> '),
    ("simulate", {"spec": "queue", "traces": 2, "depth": 4, "seed": 7, "args": ["-deadlock"]}, "2 traces generated"),
]


def main():
    manyan = str(Path(sys.argv[1]).resolve())
    with tempfile.TemporaryDirectory() as d:
        Path(d, "queue.tla").write_text(SPEC)
        Path(d, "queue.cfg").write_text("INIT Init\nNEXT Next\n")
        Path(d, "trace.ndjson").write_text('{"q": []}\n{"sent": 1}\n{"got": [1]}\n')
        requests = [{"jsonrpc": "2.0", "id": 0, "method": "initialize", "params": {"protocolVersion": "2025-06-18"}},
                    {"jsonrpc": "2.0", "method": "notifications/initialized"},
                    {"jsonrpc": "2.0", "id": "list", "method": "tools/list"}]
        requests += [{"jsonrpc": "2.0", "id": i + 1, "method": "tools/call", "params": {"name": t, "arguments": a}}
                     for i, (t, a, _) in enumerate(CALLS)]
        requests.append({"jsonrpc": "2.0", "id": "none", "method": "resources/list"})
        done = subprocess.run([manyan, "-mcp"], cwd=d, input="".join(json.dumps(r) + "\n" for r in requests),
                              capture_output=True, text=True, timeout=120)
    replies = {r["id"]: r for r in map(json.loads, done.stdout.splitlines())}
    failed = []
    if replies[0]["result"]["serverInfo"]["name"] != "manyan":
        failed.append("initialize")
    if [t["name"] for t in replies["list"]["result"]["tools"]] != [
            "check", "simulate", "validate_trace", "generate_test", "explore", "next_states", "evaluate"]:
        failed.append("tools/list")
    for i, (tool, _, expected) in enumerate(CALLS):
        r = replies[i + 1]["result"]
        if r["isError"] or expected not in r["content"][0]["text"]:
            failed.append(f"{tool}: {r}")
    if replies["none"].get("error", {}).get("code") != -32601:
        failed.append("an unknown method")
    for f in failed:
        print("FAIL", f)
    print(f"mcp {len(CALLS) + 3 - len(failed)}/{len(CALLS) + 3}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
