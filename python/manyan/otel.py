"""OpenTelemetry spans to trace events (docs/standards/trace.md):

    python -m manyan.otel MAPPING FILE... > trace.ndjson

FILE holds OTLP/JSON trace exports, one JSON object, or one on each line as
the collector's file exporter writes them. MAPPING says which spans are
events:

    {"node": "service.name",
     "events": {"acquire": {"name": "Lock",
                            "state": {"count": "lock.count"},
                            "fields": {"key": "lock.key"}}}}

"node" is the resource attribute that names a span's node; "events" maps a
span's name to an event: its name, and which attributes are variables
("state") or other fields. An attribute a span has not is left out: a
variable not logged. Other spans are dropped, and counted.

The events' clocks come from what orders spans for certain: a node's spans
by their start times, and a span after its parent. No two nodes' clocks are
compared."""
import json
import sys

RESERVED = {"name", "nid", "state", "clock"}


class TraceError(Exception):
    """Spans that give no trace, and why."""


def _value(v):
    """An OTLP AnyValue as JSON's."""
    if "stringValue" in v:
        return v["stringValue"]
    if "boolValue" in v:
        return v["boolValue"]
    if "intValue" in v:
        return int(v["intValue"])
    if "doubleValue" in v and float(v["doubleValue"]).is_integer():
        return int(v["doubleValue"])
    if "arrayValue" in v:
        return [_value(x) for x in v["arrayValue"].get("values", [])]
    if "kvlistValue" in v:
        return _attributes(v["kvlistValue"].get("values", []))
    raise TraceError(f"an attribute's value TLA+ has none for: {json.dumps(v)}")


class _Attributes(dict):
    """Attributes by key, a value converted as it is taken: one no rule takes may be any."""

    def __getitem__(self, key):
        return _value(super().__getitem__(key))


def _attributes(pairs):
    a = _Attributes((p["key"], p.get("value", {})) for p in pairs)
    return {k: a[k] for k in a}


def _exports(text):
    try:
        return [json.loads(text)]
    except json.JSONDecodeError:
        return [json.loads(line) for line in text.split("\n") if line.strip()]


def _spans(texts, node):
    """Every span: its id, its parent's, its node, start, name and attributes."""
    spans = {}
    for text in texts:
        for export in _exports(text):
            for resource in export.get("resourceSpans", []):
                on = _Attributes((p["key"], p.get("value", {})) for p in resource.get("resource", {}).get("attributes", []))
                for scope in resource.get("scopeSpans", []):
                    for s in scope.get("spans", []):
                        if node not in on:
                            raise TraceError(f"span {s.get('name')}: its resource has no attribute {node}")
                        key = (s.get("traceId", ""), s["spanId"])
                        parent = (s.get("traceId", ""), s["parentSpanId"]) if s.get("parentSpanId") else None
                        attributes = _Attributes((p["key"], p.get("value", {})) for p in s.get("attributes", []))
                        spans[key] = {"parent": parent, "nid": str(on[node]), "start": int(s["startTimeUnixNano"]),
                                      "name": s.get("name", ""), "attributes": attributes}
    return spans


def _ancestor(spans, a, b):
    """Whether span a is b or above it."""
    seen = set()
    while b in spans and b not in seen:
        if a == b:
            return True
        seen.add(b)
        b = spans[b]["parent"]
    return False


def _clocks(spans, kept):
    """Each span's Lamport clock: an event's is past every span's it follows."""
    after = {k: [] for k in spans}
    before = {k: 0 for k in spans}

    def order(a, b):
        after[a].append(b)
        before[b] += 1

    nodes = {}
    for k, s in spans.items():
        if s["parent"] in spans:
            order(s["parent"], k)
        nodes.setdefault(s["nid"], []).append(k)
    for nid, keys in nodes.items():
        keys.sort(key=lambda k: spans[k]["start"])
        last = None   # the event before, on this node
        for k in keys:
            if k not in kept:
                continue
            if last is not None:
                if spans[last]["start"] < spans[k]["start"] or _ancestor(spans, last, k):
                    order(last, k)
                elif _ancestor(spans, k, last):
                    order(k, last)
                else:
                    raise TraceError(f"node {nid}: nothing orders the spans {spans[last]['name']} and {spans[k]['name']}, "
                                     "which start at the same time")
            last = k
    clocks = {k: 0 for k in spans}
    ready = [k for k in spans if not before[k]]
    done = 0
    while ready:
        k = ready.pop()
        done += 1
        clocks[k] += k in kept
        for b in after[k]:
            clocks[b] = max(clocks[b], clocks[k])
            before[b] -= 1
            if not before[b]:
                ready.append(b)
    if done != len(spans):
        raise TraceError("a span starts before one it comes after: the parents and the start times disagree")
    return clocks


def events(texts, mapping):
    """The events of the spans in texts, OTLP/JSON, under mapping, in the
    order of their clocks, and the number of spans no rule matched."""
    rules = mapping["events"]
    spans = _spans(texts, mapping["node"])
    kept = {k for k, s in spans.items() if s["name"] in rules}
    clocks = _clocks(spans, kept)
    made = []
    for k in kept:
        s, rule = spans[k], rules[spans[k]["name"]]
        a = s["attributes"]
        event = {"name": rule.get("name", s["name"]), "nid": s["nid"], "clock": clocks[k],
                 "state": {v: a[at] for v, at in rule.get("state", {}).items() if at in a}}
        for field, at in rule.get("fields", {}).items():
            if field in RESERVED or field.startswith("_"):
                raise TraceError(f"{field} is not a name for a project's field")
            if at in a:
                event[field] = a[at]
        made.append((event["clock"], event["nid"].encode(), s["start"], event))
    made.sort(key=lambda m: m[:3])
    return [m[3] for m in made], len(spans) - len(kept)


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if len(argv) < 2:
        sys.exit("usage: python -m manyan.otel MAPPING FILE...")
    try:
        texts = []
        for name in argv[1:]:
            with open(name, encoding="utf-8") as f:
                texts.append(f.read())
        with open(argv[0], encoding="utf-8") as f:
            made, dropped = events(texts, json.load(f))
    except (OSError, ValueError, KeyError, TraceError) as e:
        sys.exit(f"manyan.otel: {e!r}" if isinstance(e, KeyError) else f"manyan.otel: {e}")
    print('{"tag":"trace-header","schema":"0.1"}')
    for event in made:
        print(json.dumps({"tag": "trace", "event": event}, separators=(",", ":")))
    print(f"manyan.otel: {len(made)} events, {dropped} spans no rule matched", file=sys.stderr)


if __name__ == "__main__":
    main()
