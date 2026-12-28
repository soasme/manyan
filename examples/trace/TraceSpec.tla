----------------------------- MODULE TraceSpec -----------------------------
(* What a trace specification needs whatever the system: reading a trace of
   docs/standards/trace.md, matching events to actions, partial states, and
   the check that the whole trace was followed. A trace specification is
   this module, the system's, and a table of its events:

       Next == \/ IsEvent("Lock")   /\ Lock(Event.nid)
               \/ IsEvent("Unlock") /\ Unlock(Event.nid)

   It is checked with INIT from TraceInit and its own Init, VIEW and PROPERTY
   from TraceView and TraceMatched, CHECK_DEADLOCK FALSE, and one worker.
   It runs under TLC and under Manyan, each with CommunityModules for Json
   and IOUtils; Manyan needs -allow-io to read the trace. *)
EXTENDS Naturals, Sequences, Json, IOUtils, TLC

VARIABLE l    \* the event to take next

(* The trace's file: the environment's TRACE, else trace.ndjson. *)
TraceFile == IF "TRACE" \in DOMAIN IOEnv THEN IOEnv.TRACE ELSE "trace.ndjson"

(* The events of the lines tagged "trace", in the file's order. *)
TraceEvents(file) ==
    LET lines == SelectSeq(ndJsonDeserialize(file), LAMBDA line : "tag" \in DOMAIN line /\ line.tag = "trace")
    IN  [i \in DOMAIN lines |-> lines[i].event]

Trace == TLCEval(TraceEvents(TraceFile))

Event == Trace[l]

TraceInit == l = 1

(* Takes the next event, if it is of this name. *)
IsEvent(name) == /\ l <= Len(Trace)
                 /\ Event.name = name
                 /\ l' = l + 1

(* value is what the event logs of variable, if it logs it: one it leaves
   out is free, for the specification to choose. *)
Logged(variable, value) == variable \in DOMAIN Event.state => value = Event.state[variable]

(* A state is one more event along even where the system's variables are
   as they were: VIEW <<vars, l>>. *)
TraceView(vars) == <<vars, l>>

(* The trace was followed to its end: no behaviour stops before. *)
TraceMatched == [](l <= Len(Trace) => [](TLCGet("queue") = 1 \/ l > Len(Trace)))
=============================================================================
