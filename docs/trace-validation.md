# Checking a system's logs against its spec

Trace validation asks whether a run of the real system is a behavior of its
TLA⁺ specification. This goes from the system's code to a check that fails
a build. The example is [`examples/trace`](../examples/trace), a lock held
by one of two nodes.

## 1 Log

Log one event for each step the specification takes: not more, or a step
has no action to be, and not fewer, or an action is asked to do two steps'
work. In each, log the variables of the specification the code can see, as
they are after the step. One the code cannot see is left out: the model
chooses it.

Write them in [the trace schema](standards/trace.md), one JSON object a line:

```json
{"tag":"trace","event":{"name":"Lock","nid":"1","state":{"count":1}}}
{"tag":"trace","event":{"name":"Unlock","nid":"1","state":{}}}
```

Lines without `"tag":"trace"` are skipped, so the events can go to the log
the system already writes. A system instrumented with OpenTelemetry need
not log twice: [`manyan.otel`](../examples/trace/README.md#from-opentelemetry)
writes the events from its spans.

## 2 Order the events of several nodes

One process that logs for all its nodes, as a test harness does, has
written them in order. Nodes that log for themselves need a logical clock:
each raises its clock at every event, and past the clock of every message
it receives, and logs it as `clock`. Sort by `clock`. Do not sort by wall
clocks, which put an effect before its cause
([Merging](standards/trace.md#3-merging)).

## 3 Say which action each event is

There are two ways.

**States alone.** If every event logs enough of the state to tell which
step it was, no trace specification is needed: give the states, a record a
line, to [`-validateTrace`](manual.md#trace-validation) with the
specification you have.

```sh
manyan -validateTrace states.ndjson -config Lock.cfg Lock
```

**A trace specification**, when an event names the action.
[`TraceSpec`](../examples/trace/TraceSpec.tla) reads the trace and checks
that it was followed; what is left to write is a line for each event
([`LockTrace`](../examples/trace/LockTrace.tla)):

```tla
EXTENDS TraceSpec
VARIABLES holder, count
Init == TraceInit /\ holder = "none" /\ count = 0
Next == \/ IsEvent("Lock")   /\ Lock(Event.nid)   /\ Logged("count", count')
        \/ IsEvent("Unlock") /\ Unlock(Event.nid) /\ Logged("count", count')
View == TraceView(vars)
```

```
INIT Init
NEXT Next
VIEW View
PROPERTY TraceMatched
CHECK_DEADLOCK FALSE
```

`Lock` and `Unlock` are the system specification's actions; here the
module defines them itself. Run it with one worker:

```sh
manyan -DTLA-Library=CommunityModules.jar -allow-io LockTrace
```

`TRACE=other.ndjson` reads another trace.

## 4 Read the result

The exit status is 0 if the run is a behavior of the specification and 12
if it is not. Suppose the lock's log says in its second event that node 2
unlocks the lock node 1 holds. A trace specification gives
`TraceMatched`'s violation, with the states that were followed:

```
Error: Temporal property TraceMatched was violated.
...
State 2: <Next line 14, col 12 to line 14, col 76 of module LockTrace>
/\ l = 2
/\ holder = "1"
/\ count = 1
```

The last state shown has `l = 2`: the second event is the one no action
can take. Look there at the code that logged it, the event before it, and
the action it names. Either the code is wrong, or the specification says
less than the code does.

`-validateTrace` says more. With the lock as module `L`, whose `Next` is
`\E n \in {"1", "2"} : Lock(n) \/ Unlock(n)`, and these states,

```json
{"holder":"none"}
{"holder":"1","count":1}
{"holder":"2"}
```

it prints the behavior that got furthest, then:

```
The trace's state 3 is {"holder":"2"}.
Steps matched, and what the spec chose:
  1 Initial predicate: count = 0
  2 Lock
Unlock, 1 successor, the closest differing in holder: the spec has "none", the trace "2"
No successor has the trace's holder.
```

Read it from the bottom. No step from state 2 gives `holder` the value
`"2"`. The one action that was enabled, `Unlock`, would give `"none"`: the
log lacks the unlock, or the code took the lock without one.
`-validateReport report.json` writes the same as JSON, for a passing trace
too ([the manual](manual.md#trace-validation)).

## 5 In CI

The check is a command that exits 12 on failure, so a job needs no more
than the trace, the modules and Manyan. A GitHub Actions workflow for the
lock, with its files in `spec/`:

```yaml
name: trace
on: [push, pull_request]
jobs:
  trace:
    runs-on: ubuntu-24.04
    steps:
      - uses: actions/checkout@v4
      - run: pip install manyan
      - run: curl -fsSL -o CommunityModules.jar https://github.com/tlaplus/CommunityModules/releases/download/202612160103/CommunityModules-deps.jar
      - run: cd spec && manyan -DTLA-Library=../CommunityModules.jar -allow-io LockTrace
```

In a real job a step before the last one runs the system's tests and
writes the log, and `TRACE=path` names it.

A long trace costs time and memory in proportion to its states' size; a
specification whose state keeps the whole log grows with the square of the
trace.

## 6 etcd/raft's log

[etcd/raft](https://github.com/etcd-io/raft/blob/main/tla/README.md) logs
its state transitions and checks them against its specification with
`Traceetcdraft.tla`. This repository runs that trace specification, unchanged,
on the log etcd ships (`tla/example.ndjson`, 4,888 events):

```sh
make etcd-example                  # the whole log
make etcd-example MAX_TRACE=2000   # its first 2000 events
```

The [Makefile](../Makefile) fetches etcd/raft (Apache-2.0) at a pinned
commit, so none of its files are copied here. The
[`traces`](../.github/workflows/traces.yml) workflow is the CI job: it fails
where the check does, and puts Manyan's time and peak memory beside TLC's in
the run's summary. A change to the checker runs 2000 events; a weekly run
and the release gates run the whole log.

| etcd/raft | Manyan | TLC, as `validate.sh` runs it |
|---|---:|---:|
| 2000 events | 16 s, 169 MB | 2 min 20 s, 2.98 GB |
| 4,888 events | 11 min 22 s, 1.55 GB | 40 min 32 s, 4.44 GB |

Each is one run: TLC's and Manyan's 2000 events on GitHub's `ubuntu-24.04`
runners, Manyan's whole log on a shared 8-core Linux machine at a load of 10
to 19, so compare that row roughly.

The state of this specification keeps each node's log, so time and memory
grow faster than the trace, in TLC too.
