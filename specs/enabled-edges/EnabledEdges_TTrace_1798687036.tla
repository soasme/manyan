---- MODULE EnabledEdges_TTrace_1798687036 ----
EXTENDS Sequences, TLCExt, EnabledEdges, Toolbox, Naturals, TLC

_expression ==
    LET EnabledEdges_TEExpression == INSTANCE EnabledEdges_TEExpression
    IN EnabledEdges_TEExpression!expression
----

_trace ==
    LET EnabledEdges_TETrace == INSTANCE EnabledEdges_TETrace
    IN EnabledEdges_TETrace!trace
----

_inv ==
    ~(
        TLCGet("level") = Len(_TETrace)
        /\
        rel = (<<{}, {}>>)
        /\
        edges = (<<{}, {}, {}>>)
        /\
        acts = (<<{}, {}, {}>>)
        /\
        done = ({1, 2, 3})
    )
----

_init ==
    /\ acts = _TETrace[1].acts
    /\ done = _TETrace[1].done
    /\ rel = _TETrace[1].rel
    /\ edges = _TETrace[1].edges
----

_next ==
    /\ \E i,j \in DOMAIN _TETrace:
        /\ \/ /\ j = i + 1
              /\ i = TLCGet("level")
        /\ acts  = _TETrace[i].acts
        /\ acts' = _TETrace[j].acts
        /\ done  = _TETrace[i].done
        /\ done' = _TETrace[j].done
        /\ rel  = _TETrace[i].rel
        /\ rel' = _TETrace[j].rel
        /\ edges  = _TETrace[i].edges
        /\ edges' = _TETrace[j].edges

\* Uncomment the ASSUME below to write the states of the error trace
\* to the given file in Json format. Note that you can pass any tuple
\* to `JsonSerialize`. For example, a sub-sequence of _TETrace.
    \* ASSUME
    \*     LET J == INSTANCE Json
    \*         IN J!JsonSerialize("EnabledEdges_TTrace_1798687036.json", _TETrace)

=============================================================================

 Note that you can extract this module `EnabledEdges_TEExpression`
  to a dedicated file to reuse `expression` (the module in the 
  dedicated `EnabledEdges_TEExpression.tla` file takes precedence 
  over the module `EnabledEdges_TEExpression` below).

---- MODULE EnabledEdges_TEExpression ----
EXTENDS Sequences, TLCExt, EnabledEdges, Toolbox, Naturals, TLC

expression == 
    [
        \* To hide variables of the `EnabledEdges` spec from the error trace,
        \* remove the variables below.  The trace will be written in the order
        \* of the fields of this record.
        acts |-> acts
        ,done |-> done
        ,rel |-> rel
        ,edges |-> edges
        
        \* Put additional constant-, state-, and action-level expressions here:
        \* ,_stateNumber |-> _TEPosition
        \* ,_actsUnchanged |-> acts = acts'
        
        \* Format the `acts` variable as Json value.
        \* ,_actsJson |->
        \*     LET J == INSTANCE Json
        \*     IN J!ToJson(acts)
        
        \* Lastly, you may build expressions over arbitrary sets of states by
        \* leveraging the _TETrace operator.  For example, this is how to
        \* count the number of times a spec variable changed up to the current
        \* state in the trace.
        \* ,_actsModCount |->
        \*     LET F[s \in DOMAIN _TETrace] ==
        \*         IF s = 1 THEN 0
        \*         ELSE IF _TETrace[s].acts # _TETrace[s-1].acts
        \*             THEN 1 + F[s-1] ELSE F[s-1]
        \*     IN F[_TEPosition - 1]
    ]

=============================================================================



Parsing and semantic processing can take forever if the trace below is long.
 In this case, it is advised to uncomment the module below to deserialize the
 trace from a generated JSON file.

\*
\*---- MODULE EnabledEdges_TETrace ----
\*EXTENDS EnabledEdges, TLC, Json
\*
\*trace == LET s == JsonDeserialize("EnabledEdges_TTrace_1798687036.trace.json").counterexample.state
\*         IN [i \in DOMAIN s |-> s[i][2]]
\*
\*=============================================================================
\*

---- MODULE EnabledEdges_TETrace ----
EXTENDS EnabledEdges, TLC

trace == 
    <<
    ([rel |-> <<{}, {}>>,edges |-> <<{}, {}, {}>>,acts |-> <<{}, {}, {}>>,done |-> {}]),
    ([rel |-> <<{}, {}>>,edges |-> <<{}, {}, {}>>,acts |-> <<{}, {}, {}>>,done |-> {1}]),
    ([rel |-> <<{}, {}>>,edges |-> <<{}, {}, {}>>,acts |-> <<{}, {}, {}>>,done |-> {1, 2}]),
    ([rel |-> <<{}, {}>>,edges |-> <<{}, {}, {}>>,acts |-> <<{}, {}, {}>>,done |-> {1, 2, 3}])
    >>
----


=============================================================================

---- CONFIG EnabledEdges_TTrace_1798687036 ----
CONSTANTS
    Mode = "as_built"
    Cut = { 3 }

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
\* Generated on Thu Dec 31 03:17:52 UTC 2026