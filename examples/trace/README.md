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
