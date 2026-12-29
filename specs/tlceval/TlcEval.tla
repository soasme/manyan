---- MODULE TlcEval ----
(***************************************************************************)
(* When TLCEval keeps a value (#1331, #1293).                              *)
(*                                                                         *)
(* TLC computes the value of TLCEval of a constant expression once, and    *)
(* gives it again, only where its context binds nothing.  An evaluation    *)
(* reaches the TLCEval along a path of constructs, from the formula being  *)
(* checked inwards; each construct adds to TLC's context or leaves it:     *)
(*                                                                         *)
(*   quant      a quantifier, CHOOSE or function constructor: binds        *)
(*   param      the body of an operator with parameters: binds             *)
(*   inst_param a definition of a parameterized instance, I(c)!K: binds    *)
(*   let_rest   the body of a LET that has a definition without            *)
(*              parameters, or a later such definition of it: binds        *)
(*   let_first  the first definition without parameters of a LET: the      *)
(*              LET's own context, unchanged                               *)
(*   let_ops    a LET with only operators: unchanged                       *)
(*   ref        a definition without parameters: the caller's, unchanged   *)
(*   inst       a definition of an instance without parameters: unchanged  *)
(*                                                                         *)
(* The one TLCEval here is of TLCGet("level"), whose value shows whether   *)
(* it was computed now or kept.  Every path reaches the same TLCEval,      *)
(* which keeps at most one value.                                          *)
(*                                                                         *)
(* Rule is what the checker does: "tlc" as above; "reset", a definition    *)
(* without parameters starts with an empty context (#1331); "letbinds",    *)
(* a LET's first definition counts as in the LET's body (#1293).           *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANTS Rule,       \* "tlc", "reset" or "letbinds"
          MaxDepth,   \* constructs on a path
          MaxLevel    \* levels of the state space

Adds == {"quant", "param", "inst_param", "let_rest"}
Constructs == Adds \cup {"let_first", "let_ops", "ref", "inst"}
Paths == UNION {[1..n -> Constructs] : n \in 0..MaxDepth}

\* What TLC's context binds at the end of path p.
TlcBinds(p) == \E i \in 1..Len(p) : p[i] \in Adds

\* What the checker takes it to bind.
Binds(p) ==
    CASE Rule = "tlc"      -> TlcBinds(p)
      [] Rule = "reset"    -> \E i \in 1..Len(p) :
                                 /\ p[i] \in Adds
                                 /\ \A j \in (i + 1)..Len(p) : p[j] \notin {"ref", "inst"}
      [] Rule = "letbinds" -> TlcBinds(p) \/ \E i \in 1..Len(p) : p[i] = "let_first"

VARIABLES level,  \* the level of the state whose formulas are evaluated
          kept,   \* the value the TLCEval keeps, 0 none
          first,  \* the level TLC would keep it at, 0 none
          path,   \* the path of the last evaluation
          value   \* the value it got, 0 none yet

vars == <<level, kept, first, path, value>>

Init == level = 1 /\ kept = 0 /\ first = 0 /\ path = <<>> /\ value = 0

Evaluate(p) ==
    /\ path' = p
    /\ IF Binds(p)
       THEN value' = level /\ UNCHANGED kept
       ELSE IF kept = 0 THEN value' = level /\ kept' = level
            ELSE value' = kept /\ UNCHANGED kept
    /\ first' = IF ~TlcBinds(p) /\ first = 0 THEN level ELSE first
    /\ UNCHANGED level

Deeper ==
    /\ level < MaxLevel
    /\ level' = level + 1
    /\ path' = <<>> /\ value' = 0
    /\ UNCHANGED <<kept, first>>

Next == Deeper \/ \E p \in Paths : Evaluate(p)

Spec == Init /\ [][Next]_vars

----
\* Where TLC's context binds something, the value is computed now.
InContext == value # 0 /\ TlcBinds(path) => value = level

\* Where it binds nothing, the value is the one TLC first computed there.
Kept == value # 0 /\ ~TlcBinds(path) => value = first

\* The hidden violation: with K == TLCEval(TLCGet("level")),
\*     Init == x = 0        Next == x < 4 /\ x' = x + 1
\*     C == \A q \in {0} : K < 3
\* C is false from level 3 on, which TLC reports.  A checker that starts K
\* with an empty context keeps level 1's value and finds no error.
Hidden == value # 0 /\ path = <<"quant", "ref">> /\ level >= 3 => ~(value < 3)
====
