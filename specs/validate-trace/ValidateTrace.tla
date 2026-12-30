---- MODULE ValidateTrace ----
(***************************************************************************)
(* -validateTrace FILE: whether the spec has a behavior whose states are  *)
(* the trace's, each line naming some of the variables. The checker must   *)
(* say valid exactly when there is such a behavior (Sound, Complete), and  *)
(* else name the first line no behavior reaches (Index) after a behavior   *)
(* that has the lines before it (Shown). Its answer is the same in any     *)
(* order the states of a level are expanded, as with -workers.             *)
(*                                                                         *)
(* The search's level n keeps only the states the trace's line n matches,  *)
(* one of each on a level, apart from the other levels'. No step is taken  *)
(* from the last line's states. A state repeated in the trace is a step    *)
(* only where Next allows it. An empty trace has no first state: it is     *)
(* rejected.                                                               *)
(*                                                                         *)
(* The spec traced is a small one of two variables, a and b, a state s     *)
(* being a = s \div 2, b = s % 2: nondeterministic, with states that may   *)
(* repeat (1, 2), ones that may not, and one with no step (3). Swapping a  *)
(* and b (states 1 and 2) is its symmetry. Every trace of up to MaxLen     *)
(* lines is checked.                                                       *)
(*                                                                         *)
(* The design is Follow = "all", Omitted = "free", Seen = "level",         *)
(* Accept = "whole" and Symmetry = FALSE; each hunt changes one. Symmetry  *)
(* = TRUE is what the code does with SYMMETRY in the config, a fault       *)
(* (#1908).                                                                *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen,     \* the longest trace
          Follow,     \* "all" the successors that match, or the "first"
          Omitted,    \* a variable a line leaves out: "free", or read as "zero"
          Seen,       \* states kept once a "level", or once in the "search"
          Accept,     \* valid where the "whole" trace is matched, or any "prefix"
          Symmetry    \* states alike but for the symmetry are kept once

VARIABLES trace,      \* the lines
          level,      \* the level being expanded; 0 is before the initial states
          todo,       \* its states still to expand, each with a behavior to it
          next,       \* the states the level after keeps, likewise
          seen,       \* every state kept so far
          best,       \* a behavior to a state of the deepest level kept
          phase       \* "run" or "done"

vars == <<trace, level, todo, next, seen, best, phase>>

(* The spec traced *)
States == 0..3
Inits == {0, 1, 2}
Succ(s) == CASE s = 0 -> {1, 2} [] s \in {1, 2} -> {s, 3} [] s = 3 -> {}
Class(s) == IF Symmetry /\ s \in {1, 2} THEN {1, 2} ELSE {s}

Values == {-1, 0, 1}   \* -1: the line leaves the variable out
Lines == [a : Values, b : Values]
Traces == UNION {[1..n -> Lines] : n \in 0..MaxLen}

Has(want, have) == IF want = -1 THEN Omitted = "free" \/ have = 0 ELSE want = have
Match(s, line) == Has(line.a, s \div 2) /\ Has(line.b, s % 2)

(* The reference: the states a behavior having the first n lines ends in. *)
RECURSIVE Reached(_, _)
Free(s, line) == (line.a = -1 \/ line.a = s \div 2) /\ (line.b = -1 \/ line.b = s % 2)
Reached(t, n) == IF n = 1 THEN {s \in Inits : Free(s, t[1])}
                 ELSE {u \in UNION {Succ(s) : s \in Reached(t, n - 1)} : Free(u, t[n])}
RefValid == Len(trace) > 0 /\ Reached(trace, Len(trace)) # {}
RefFailed == CHOOSE n \in 1..Len(trace) : Reached(trace, n) = {} /\ \A m \in 1..(n - 1) : Reached(trace, m) # {}

(* The search *)
Min(S) == CHOOSE x \in S : \A y \in S : x <= y

\* The initial states come from no state: an empty behavior.
Init == /\ trace \in Traces
        /\ level = 0 /\ todo = {<<>>} /\ next = {} /\ seen = {} /\ best = <<>> /\ phase = "run"

After(path) == IF path = <<>> THEN Inits ELSE Succ(path[Len(path)])
Lasts(set) == {p[Len(p)] : p \in set}

\* Expands one state of the level, in any order.
Expand(p) ==
    LET matched == {u \in After(p) : level < Len(trace) /\ Match(u, trace[level + 1])}
        tried == IF Follow = "first" /\ matched # {} THEN {Min(matched)} ELSE matched
        held == IF Seen = "level" THEN Lasts(next) ELSE seen
        new == {u \in tried : Class(u) \cap held = {} /\ u = Min(Class(u) \cap tried)}
    IN /\ next' = next \cup {Append(p, u) : u \in new}
       /\ seen' = seen \cup new
       /\ todo' = todo \ {p}
       /\ UNCHANGED <<trace, level, best, phase>>

\* The level is done: on to the next one, or the verdict.
Advance ==
    /\ todo = {}
    /\ IF next = {} THEN phase' = "done" /\ UNCHANGED <<level, todo, next, best>>
       ELSE /\ level' = level + 1 /\ todo' = next /\ next' = {}
            /\ best' = CHOOSE p \in next : TRUE
            /\ UNCHANGED phase
    /\ UNCHANGED <<trace, seen>>

Next == \/ (phase = "run" /\ ((\E p \in todo : Expand(p)) \/ Advance))
        \/ (phase = "done" /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars /\ WF_vars(Next /\ phase = "run")

(* The answer *)
Valid == level >= 1 /\ (Accept = "prefix" \/ level = Len(trace))
Status == IF Valid THEN 0 ELSE 12

(* Guarantees *)
Sound == phase = "done" /\ Status = 0 => RefValid
Complete == phase = "done" /\ RefValid => Status = 0
Index == phase = "done" /\ Status = 12 /\ Len(trace) > 0 => level + 1 = RefFailed

\* The behavior printed is one of the spec, and has the lines before the one named.
Shown == phase = "done" /\ level >= 1 =>
           /\ Len(best) = level
           /\ best[1] \in Inits
           /\ \A i \in 1..(level - 1) : best[i + 1] \in Succ(best[i])
           /\ \A i \in 1..level : Free(best[i], trace[i])

Answers == <>(phase = "done")

====
