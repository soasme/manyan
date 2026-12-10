---- MODULE RecSubset ----
\* A function defined recursively over SUBSET S, a set ref enumerates.
EXTENDS Naturals
VARIABLE s
Init == s = {}
Next == \E x \in 1..3 : s' = s \cup {x}
Sum(S) == LET sum[T \in SUBSET S] ==
                IF T = {} THEN 0 ELSE LET e == CHOOSE e \in T : \A f \in T : e <= f IN e + sum[T \ {e}]
          IN sum[S]
Bound == Sum(s) <= 6
Small == Sum(s) <= 5
====
