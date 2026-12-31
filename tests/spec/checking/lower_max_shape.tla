---- MODULE lower_max_shape ----
\* -jit lowers an operator that is exactly the standard Maximum or Minimum
\* (specs/jit-shape) to a loop over the set's members: the comparison folded
\* from the definition's constant, which is one of the numbers compared (Top
\* of {0, 1} is 2, Low of {7, 8} is 6), and -1 and 7 for the empty set.
\* A definition that is not that shape (Tie: = for >=) is the engine's, and
\* so is a set that is not a subset's words (Over, of a constant set).
\* lowered: none given up
EXTENDS Integers
VARIABLES s, hi, lo, top, low, tie, over, cur, flt, ok
Maximum(S) == LET Max[T \in SUBSET S] ==
                    IF T = {} THEN -1
                    ELSE LET n == CHOOSE n \in T : TRUE
                             r == Max[T \ {n}]
                         IN IF n >= r THEN n ELSE r
              IN Max[S]
Minimum(S) == LET Min[T \in SUBSET S] ==
                    IF T = {} THEN 7
                    ELSE LET n == CHOOSE n \in T : TRUE
                             r == Min[T \ {n}]
                         IN IF n < r THEN n ELSE r
              IN Min[S]
Top(S) == LET Max[T \in SUBSET S] ==
                IF T = {} THEN 2
                ELSE LET n == CHOOSE n \in T : TRUE
                         r == Max[T \ {n}]
                     IN IF n > r THEN n ELSE r
          IN Max[S]
Low(S) == LET Min[T \in SUBSET S] ==
                IF T = {} THEN 6
                ELSE LET n == CHOOSE n \in T : TRUE
                         r == Min[T \ {n}]
                     IN IF n <= r THEN n ELSE r
          IN Min[S]
Tie(S) == LET Max[T \in SUBSET S] ==
                IF T = {} THEN 0
                ELSE LET n == CHOOSE n \in T : TRUE
                         r == Max[T \ {n}]
                     IN IF n = r THEN n ELSE r
          IN Max[S]
\* what the definitions say: the largest or smallest of c and the members
Ref(S, c) == CHOOSE x \in S \cup {c} : \A y \in S \cup {c} : y <= x
Floor(S, c) == CHOOSE x \in S \cup {c} : \A y \in S \cup {c} : x <= y
Init == /\ s = {} /\ hi = -1 /\ lo = 7 /\ top = 2 /\ low = 6 /\ tie = 0 /\ over = 3 /\ cur = -1 /\ flt = -1 /\ ok = TRUE
Next == \E i \in 4 .. 8 :
          /\ s' = s \cup {i}
          /\ hi' = Maximum(s \cup {i})
          /\ lo' = Minimum(s \cup {i})
          /\ top' = Top(s \cup {i - 4})
          /\ low' = Low(s \cup {i})
          /\ tie' = Tie(s \cup {i})
          /\ over' = Maximum({1, 2, 3})
          /\ cur' = Maximum(s)   \* the variable's own words
          /\ flt' = Maximum({j \in 4 .. 8 : j < i})   \* a set made as it runs: its ids
          /\ ok' = /\ cur' = Ref(s, -1)
                   /\ flt' = Ref({j \in 4 .. 8 : j < i}, -1)
                   /\ hi' = Ref(s \cup {i}, -1)
                   /\ lo' = Floor(s \cup {i}, 7)
                   /\ top' = Ref(s \cup {i - 4}, 2)
                   /\ low' = Floor(s \cup {i}, 6)
TypeOK == /\ s \in SUBSET (4 .. 8) /\ hi \in -1 .. 8 /\ lo \in 4 .. 7 /\ top \in 2 .. 8 /\ low \in 4 .. 6
          /\ tie \in 0 .. 8 /\ over \in 0 .. 8 /\ cur \in -1 .. 8 /\ flt \in -1 .. 8 /\ ok \in BOOLEAN
Values == ok /\ over = 3
====
INIT Init
NEXT Next
INVARIANTS TypeOK Values
