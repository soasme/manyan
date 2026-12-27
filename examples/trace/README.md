# Trace validation

[`TraceSpec.tla`](TraceSpec.tla) is what trace specifications share, over
events of [the trace schema](../../docs/standards/trace.md).
[`LockTrace.tla`](LockTrace.tla) is one, of the trace in `trace.ndjson`:

It reads the trace with CommunityModules' `Json` and `IOUtils`, which come
as a [package](../../docs/tlasm.md) or as a jar:

```sh
manyan -DTLA-Library=CommunityModules.jar -allow-io LockTrace
```

It holds if the trace is a behaviour of the lock. `TRACE=other.ndjson` reads
another trace.

## From OpenTelemetry

`manyan.otel`, of the `manyan` Python package, writes a trace from OTLP/JSON
spans under a mapping from span names to events:

```sh
python3 -m manyan.otel mapping.json spans.json > trace.ndjson
```

[`spans.json`](spans.json) holds two nodes' spans, the second node's clock
behind the first's: each node's start times and the spans' parents order
them, never one node's clock against another's. So a span that follows
another node's must have it as a parent, or be its child.
