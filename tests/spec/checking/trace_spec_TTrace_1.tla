\* The trace spec TLC writes, checked as the root module: its configuration
\* in the same file, read with -config, its other modules too.
\* options: -config trace_spec_TTrace_1.tla
---- MODULE trace_spec_TTrace_1 ----
EXTENDS trace_spec, Sequences, TLCExt, Toolbox, trace_spec_TEConstants, Naturals, TLC

_expression ==
    LET trace_spec_TEExpression == INSTANCE trace_spec_TEExpression
    IN trace_spec_TEExpression!expression
----

_trace ==
    LET trace_spec_TETrace == INSTANCE trace_spec_TETrace
    IN trace_spec_TETrace!trace
----

_inv ==
    ~(
        TLCGet("level") = Len(_TETrace)
        /\
        log = (<<[who |-> a, at |-> 0, kind |-> "inc"], [who |-> a, at |-> 1, kind |-> "inc"]>>)
        /\
        x = (2)
        /\
        seen = ((a :> {0, 1}))
    )
----

_init ==
    /\ seen = _TETrace[1].seen
    /\ x = _TETrace[1].x
    /\ log = _TETrace[1].log
----

_next ==
    /\ \E i,j \in DOMAIN _TETrace:
        /\ \/ /\ j = i + 1
              /\ i = TLCGet("level")
        /\ seen  = _TETrace[i].seen
        /\ seen' = _TETrace[j].seen
        /\ x  = _TETrace[i].x
        /\ x' = _TETrace[j].x
        /\ log  = _TETrace[i].log
        /\ log' = _TETrace[j].log

\* Uncomment the ASSUME below to write the states of the error trace
\* to the given file in Json format. Note that you can pass any tuple
\* to `JsonSerialize`. For example, a sub-sequence of _TETrace.
    \* ASSUME
    \*     LET J == INSTANCE Json
    \*         IN J!JsonSerialize("trace_spec_TTrace_1.json", _TETrace)

=============================================================================

 Note that you can extract this module `trace_spec_TEExpression`
  to a dedicated file to reuse `expression` (the module in the 
  dedicated `trace_spec_TEExpression.tla` file takes precedence 
  over the module `trace_spec_TEExpression` below).

---- MODULE trace_spec_TEExpression ----
EXTENDS trace_spec, Sequences, TLCExt, Toolbox, trace_spec_TEConstants, Naturals, TLC

expression == 
    [
        \* To hide variables of the `trace_spec` spec from the error trace,
        \* remove the variables below.  The trace will be written in the order
        \* of the fields of this record.
        seen |-> seen
        ,x |-> x
        ,log |-> log
        
        \* Put additional constant-, state-, and action-level expressions here:
        \* ,_stateNumber |-> _TEPosition
        \* ,_seenUnchanged |-> seen = seen'
        
        \* Format the `seen` variable as Json value.
        \* ,_seenJson |->
        \*     LET J == INSTANCE Json
        \*     IN J!ToJson(seen)
        
        \* Lastly, you may build expressions over arbitrary sets of states by
        \* leveraging the _TETrace operator.  For example, this is how to
        \* count the number of times a spec variable changed up to the current
        \* state in the trace.
        \* ,_seenModCount |->
        \*     LET F[s \in DOMAIN _TETrace] ==
        \*         IF s = 1 THEN 0
        \*         ELSE IF _TETrace[s].seen # _TETrace[s-1].seen
        \*             THEN 1 + F[s-1] ELSE F[s-1]
        \*     IN F[_TEPosition - 1]
    ]

=============================================================================



Parsing and semantic processing can take forever if the trace below is long.
 In this case, it is advised to uncomment the module below to deserialize the
 trace from a generated JSON file.

\*
\*---- MODULE trace_spec_TETrace ----
\*EXTENDS trace_spec, trace_spec_TEConstants, TLC, Json
\*
\*trace == LET s == JsonDeserialize("trace_spec_TTrace_1.trace.json").counterexample.state
\*         IN [i \in DOMAIN s |-> s[i][2]]
\*
\*=============================================================================
\*

---- MODULE trace_spec_TETrace ----
EXTENDS trace_spec, trace_spec_TEConstants, TLC

trace == 
    <<
    ([log |-> <<>>,x |-> 0,seen |-> (a :> {})]),
    ([log |-> <<[who |-> a, at |-> 0, kind |-> "inc"]>>,x |-> 1,seen |-> (a :> {0})]),
    ([log |-> <<[who |-> a, at |-> 0, kind |-> "inc"], [who |-> a, at |-> 1, kind |-> "inc"]>>,x |-> 2,seen |-> (a :> {0, 1})])
    >>
----


=============================================================================

---- MODULE trace_spec_TEConstants ----
EXTENDS trace_spec

CONSTANTS a

=============================================================================

---- CONFIG trace_spec_TTrace_1 ----
CONSTANTS
    N = 3
    Names = { a }
    a = a

INVARIANT
    _inv

CHECK_DEADLOCK
    \* CHECK_DEADLOCK off because of PROPERTY or INVARIANT above.
    FALSE

INIT
    _init

NEXT
    _next

CONSTANT
    _TETrace <- _trace

ALIAS
    _expression
=============================================================================
\* Generated on Sun Dec 06 11:16:13 NZDT 2026
