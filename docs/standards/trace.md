# The Trace Event Schema

Version 0.1. The events a system logs for its run to be validated against a
TLA⁺ specification.

This schema belongs to no checker. It writes down the convention of ndJSON
events read through CommunityModules' `Json` module, as in the trace
validation work of [Cirstea, Kuppe, Loillier and Merz](https://arxiv.org/abs/2404.16075)
and as [etcd/raft](https://github.com/etcd-io/raft/blob/main/tla/README.md)
writes it. Its words *MUST* and *MAY* are RFC 2119's.

## 1 A file

A trace file is UTF-8 [ndJSON](https://github.com/ndjson/ndjson-spec): one
JSON object on each line.

A line whose `tag` is `"trace"` is an event line, and its `event` is the
event. A line with another `tag`, or none, is not of this schema, and a
reader MUST skip it. So events can share a file with a system's other logs,
and a logger may add fields of its own beside `tag` and `event` (etcd's
adds `level`, `ts`, `caller` and `msg`).

```json
{"tag":"trace","event":{"name":"BecomeLeader","nid":"1","state":{"term":2,"commit":5}}}
```

### 1.1 Version

A file MAY have one header line, before its first event:

```json
{"tag":"trace-header","schema":"0.1"}
```

`schema` is `MAJOR.MINOR`. A file without a header is of version 0.1, which
is what a logger written before this schema produces. A minor version only
adds fields a reader may skip, and a major version changes a meaning: a
reader MUST refuse a major version it does not know. Until 1.0, a minor
version may change a meaning too.

## 2 An event

| field | type | | meaning |
|---|---|---|---|
| `name` | string | required | what happened, which a trace specification matches to an action |
| `nid` | string | required | the node it happened at |
| `state` | object | optional | the variables the event logs, each as it is after the event |
| `clock` | integer | optional | a logical clock ([Merging](#3-merging)) |

**Partial states.** A variable `state` does not name is not logged: a reader
MUST leave it to the specification, and MUST NOT take it to be unchanged or
empty. A logger that knows a variable did not change logs it again.

**Values** are strings, integers, Booleans, arrays and objects. A field a
specification reads MUST NOT hold `null` or a number with a fraction:
TLA⁺ has no value for them.

### 2.1 Fields a reader does not know

An event MAY have any further fields (etcd's `role`, `log`, `conf`, `msg`
and `prop`). A reader MUST skip those it does not know. A project's own
fields need no prefix: a later version of this schema adds fields only with
names that begin with `_`, which a project's MUST NOT.

## 3 Merging

The events of one node are in the order its file has them. A file that one
process wrote for all its nodes, as etcd's test harness does, orders them
all: its order is the trace's.

Events of files that different processes wrote are ordered by `clock`, a
[Lamport clock](https://lamport.azurewebsites.net/pubs/time-clocks.pdf): a
node raises its clock at each event, and to at least one past the clock of
each message it receives. A merger sorts by `clock`; events with the same
clock are concurrent, so either order is a true one, and it takes `nid`'s
byte order so that two mergers agree.

A merger MUST NOT order the events of different files by a wall-clock time,
such as `ts`, which does not give the order of causes. Where two events of
different files cannot be ordered, as when either has no `clock`, it MUST
report them, by file and line, and write no trace.

## 4 Reading etcd/raft's traces

A file that etcd/raft writes (built `-tags=with_tla`, read at
2acdff9d79e3, 4,888 events) is a file of version 0.1 as it is: every event
line has `event.name` and `event.nid`, and one process wrote it, so its
order is the trace's. The mapping is of what it logs:

| etcd/raft | in this schema |
|---|---|
| `event.state.{term, vote, commit}` | `state` |
| `event.role`, `event.log`, `event.conf` | further fields that are variables too: its specification reads them beside `state` |
| `event.msg`, `event.prop` | further fields, the event's parameters |
| `level`, `ts`, `caller`, `msg` | the logger's, skipped |

## 5 Where other traces differ

[CCF](https://github.com/microsoft/CCF)'s TLA⁺ trace validation (at
`ccf-6.0.0`; CCF has since moved to Lean) did not write this schema. Its
lines have `tag` `"raft_trace"`, the event in `msg`, the name in
`msg.function`, the node in `msg.state.node_id`, and one order for all
nodes in `h_ts`. A converter maps these to `name`, `nid`, `clock` and
further fields, and the tag to `"trace"`.

## 6 Not decided

- How a state says that a variable is partly logged, as one entry of a
  function.
- How a logged value is matched to a TLA⁺ value that JSON has no form for:
  a set, a model value, a function whose keys are not strings.
- Whether an event names the action's parameters in a standard field.
- Vector clocks, which would tell which events are concurrent.
- Integers beyond 2³¹ − 1, which CommunityModules' `Json` does not read.
