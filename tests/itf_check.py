"""Whether a document is a trace in ITF, the Informal Trace Format, as its ADR-015 says
(https://apalache-mc.org/docs/adr/015adr-trace.html, revision 2025-11-11).

usage: itf_check.py FILE...   (or validate(document) from a test)

A trace is {"#meta"?, "params"?, "vars", "states", "loop"?}; a state has a value for each of
"vars" (and, the first, each of "params"), and "#meta" if it likes. A value is a boolean, a
string, {"#bigint": "-?[0-9]+"} (a JSON number is not one), a list, {"#tup": [...]},
{"#set": [...]}, {"#map": [[key, value], ...]}, {"#unserializable": text}, a variant
{"tag": text, "value": V}, or a record, whose field names do not start with "#".
"""
import json
import re
import sys


def fail(where, what):
    raise AssertionError(f"not ITF at {where}: {what}")


def value(v, where):
    if isinstance(v, bool) or isinstance(v, str):
        return
    if isinstance(v, (int, float)):
        fail(where, f"a JSON number, {v}: an integer is {{\"#bigint\": \"{v}\"}}")
    if isinstance(v, list):
        for i, x in enumerate(v):
            value(x, f"{where}[{i}]")
        return
    if not isinstance(v, dict):
        fail(where, f"{v!r}")
    if len(v) == 1 and "#bigint" in v:
        if not isinstance(v["#bigint"], str) or not re.fullmatch(r"-?[0-9]+", v["#bigint"]):
            fail(where, f"#bigint is {v['#bigint']!r}")
    elif len(v) == 1 and ("#tup" in v or "#set" in v):
        key = "#tup" if "#tup" in v else "#set"
        if not isinstance(v[key], list):
            fail(where, f"{key} is not a list")
        for i, x in enumerate(v[key]):
            value(x, f"{where}.{key}[{i}]")
    elif len(v) == 1 and "#map" in v:
        if not isinstance(v["#map"], list):
            fail(where, "#map is not a list")
        for i, pair in enumerate(v["#map"]):
            if not (isinstance(pair, list) and len(pair) == 2):
                fail(where, f"#map[{i}] is not a pair")
            value(pair[0], f"{where}.#map[{i}][0]"), value(pair[1], f"{where}.#map[{i}][1]")
    elif len(v) == 1 and "#unserializable" in v:
        if not isinstance(v["#unserializable"], str):
            fail(where, "#unserializable is not text")
    elif set(v) == {"tag", "value"} and isinstance(v["tag"], str):
        value(v["value"], f"{where}.value")
    else:
        for k, x in v.items():
            if k.startswith("#"):
                fail(where, f"a record field {k!r}")
            value(x, f"{where}.{k}")


def validate(doc):
    if not isinstance(doc, dict):
        fail("the trace", "not an object")
    extra = set(doc) - {"#meta", "params", "vars", "states", "loop"}
    if extra:
        fail("the trace", f"fields {sorted(extra)}")
    for key in ("#meta",):
        if key in doc and not isinstance(doc[key], dict):
            fail(key, "not an object")
    for key in ("params", "vars"):
        if key in doc and not (isinstance(doc[key], list) and all(isinstance(x, str) for x in doc[key])):
            fail(key, "not a list of names")
    if "vars" not in doc or "states" not in doc or not isinstance(doc["states"], list):
        fail("the trace", "no vars, or no states")
    for i, state in enumerate(doc["states"]):
        if not isinstance(state, dict):
            fail(f"states[{i}]", "not an object")
        names = doc["vars"] + (doc.get("params", []) if i == 0 else [])
        for name in names:
            if name not in state:
                fail(f"states[{i}]", f"no value for {name}")
        for name, v in state.items():
            if name == "#meta":
                if not isinstance(v, dict):
                    fail(f"states[{i}].#meta", "not an object")
            elif name.startswith("#"):
                fail(f"states[{i}]", f"a field {name!r}")
            else:
                value(v, f"states[{i}].{name}")
    if "loop" in doc and not (isinstance(doc["loop"], int) and not isinstance(doc["loop"], bool) and 0 <= doc["loop"] < len(doc["states"])):
        fail("loop", f"{doc['loop']!r}, with {len(doc['states'])} states")
    return doc


def states(doc):
    """The states of a trace without their #meta: what two checkers must agree on."""
    return [{k: v for k, v in s.items() if k != "#meta"} for s in doc["states"]]


if __name__ == "__main__":
    for path in sys.argv[1:]:
        validate(json.load(open(path)))
        print(path, "is ITF")
