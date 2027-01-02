# Checking a running system's traces

A trace is what a system logged as it ran. `manyan` checks that the log is a
behavior of the system's TLA⁺ spec: each state follows from the one before by
a step of `Next`. When it does not, the spec or the code is wrong, or the log
says less than it should. Manyan is before 1.0, so the options here can change.

## Emit the trace

Log a line of JSON where the state changes, one object a line (ndJSON). Name
the variables of the spec you can read from the code; leave out the rest,
and the spec chooses them. A node of etcd/raft logs its name, term, vote,
commit index and role, with the event that changed them. Three rules make
a log checkable:

- Write one file in the order the steps happened. Where several processes
  log, give them one file or one clock, and sort by it.
- Log after the change, not before: the line is the state the step reached.
- Build the logging in only where asked, as etcd's `with_tla` tag does, so a
  production build pays nothing.

## Check states: `-validateTrace`

If each line names variables of the spec, no trace spec is needed. Take this
spec, `Counter.tla`, with `Counter.cfg` holding `INIT Init` and `NEXT Next`:

```tla
---- MODULE Counter ----
EXTENDS Naturals, Sequences
VARIABLES count, log
Init == count = 0 /\ log = <<>>
Inc == count < 5 /\ count' = count + 1 /\ log' = Append(log, count + 1)
Reset == count' = 0 /\ log' = Append(log, 0)
Next == Inc \/ Reset
====
```

and a log, `good.ndjson`:

```
{"count": 0}
{"count": 1}
{"count": 2}
{"count": 0}
```

```
$ manyan -config Counter.cfg -validateTrace good.ndjson Counter
The trace's 4 states are a behavior of the specification.
```

A line may name some of the variables, or none: `{}` is any state a step
reaches. The [manual](manual.md#trace-validation) says how arrays, sets and
strings are read, and ITF, the format Apalache and Quint write. Manyan writes a
counterexample in ITF too, with `-run-dir DIR`: from its own searches, and through
`-backend` from TLC, tlc-rs, bbcvc-tla-rs and Apalache ([manual](manual.md#counterexamples-in-itf)).

When a log skips a step, `{"count": 3}` after `{"count": 1}`, the exit status
is 12 and the report says where the log stopped and why (the report and
`-validateReport` are new in 0.36.0; 0.35.0 prints the behavior only):

```
Error: No behavior of the specification has the trace's first 3 states.
Error: The behavior up to this point is:
State 1: <Initial predicate>
...
The trace's state 3 is {"count":3}.
Steps matched, and what the spec chose:
  1 Initial predicate: log = <<>>
  2 Inc: log = <<1>>
Inc, 1 successor, the closest differing in count: the spec has 2, the trace 3
Reset, 1 successor, the closest differing in count: the spec has 0, the trace 3
No successor has the trace's count.
```

Read it from the top. The trace's state 3 is the third state of the file; blank lines are skipped, so it is not always the third line. The steps matched are the log's lines that the spec
explains; the values after each are what the log did not say and the spec
picked. Then each action lists its successors from those states, and the
variables where the closest one differs from the log. If no action has a
successor, the spec stops there; if the log repeats a state, the report
says that `Next` has no step that leaves a state as it is, and a trace's
steps are `Next`'s. A name in the log that is no variable of the spec is
an error at the start.

`-validateReport report.json` writes the same report as JSON, for a log that
passes as well, for a tool to show. Its fields are in the
[manual](manual.md#trace-validation).

## Check events: a trace spec

When a line is an event, not a state, such as `BecomeLeader` or
`SendAppendEntriesRequest`, write a trace spec: a module that extends the
model, reads the log, and lets the action the line names take one step. It
is TLA⁺, as in TLC's own trace validation. etcd/raft's
[Traceetcdraft.tla](https://github.com/etcd-io/raft/blob/main/tla/Traceetcdraft.tla)
is the example to copy. It reads the log with `ndJsonDeserialize` from
`Json`, in the CommunityModules, and has a property, `TraceMatched`, that
holds if some behavior matches the whole log. A failed property is the
failed trace, and the exit status is not 0.

```
$ JSON=example.ndjson MAX_TRACE=2000 manyan -allow-io \
    -DTLA-Library=CommunityModules-deps.jar \
    -config Traceetcdraft.cfg Traceetcdraft.tla
```

`-allow-io` lets the spec read the file. `-DTLA-Library` names the
CommunityModules jar, from the
[tlaplus/CommunityModules](https://github.com/tlaplus/CommunityModules/releases)
releases. The spec takes the log from
`JSON` and keeps its first `MAX_TRACE` events.

## In CI

Run the check where the tests run, and fail the build on a nonzero exit.
Install with `curl -fsSL https://manyan.julin.ai/install.sh | sh`, `pip install manyan`,
or build from source (`make`).
A job for a log your tests write:

```yaml
- run: pip install manyan
- run: manyan -config Spec.cfg -validateTrace out/trace.ndjson Spec
```

Manyan's own job, `.github/workflows/traces.yml`, checks etcd/raft's spec on
the log it ships, `tla/example.ndjson`, at the commit the Makefile pins, and
fails if it does not pass: `make etcd-example`. A push that touches the
engine checks the first 2000 events; each week, and by hand, the whole log.
The run's summary gives the check's time and peak memory beside TLC's.

## Long logs

Time and memory grow faster than the log. On a GitHub runner, the whole
etcd log, 4,888 events, takes about nine minutes and 1.4 GB; TLC takes forty
([#169](https://github.com/soasme/manyan/issues/169)). Check the first
`MAX_TRACE` events in each build and the whole log at night.
