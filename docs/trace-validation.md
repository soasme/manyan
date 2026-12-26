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
if it is not. When the lock's trace says that node 2 unlocks a lock it
never took, `-validateTrace` says how far the trace could be followed:

```
Error: No behavior of the specification has the trace's first 3 states.
Error: The behavior up to this point is:
State 1: <Initial predicate>
holder = "none"

State 2: <Next line 4, col 12 to line 4, col 52 of module L>
holder = "1"
```

and a trace specification gives `TraceMatched`'s violation, with the
states that were followed:

```
Error: Temporal property TraceMatched was violated.
...
State 3: <Next line 15, col 12 to line 15, col 76 of module LockTrace>
/\ l = 3
/\ holder = "none"
/\ count = 1
```

The last state shown has `l = 3`: the third event is the one no action can
take. Look there at the code that logged it, the event before it, and the
action it names. Either the code is wrong, or the specification says less
than the code does.

## 5 In CI

The check is a command that exits 12 on failure, so a job needs no more:

```yaml
- run: pip install manyan
- run: cd examples/trace && manyan -DTLA-Library=CommunityModules.jar -allow-io LockTrace
```

A long trace costs time and memory in proportion to its states' size; a
specification whose state keeps the whole log grows with the square of the
trace.
