---- MODULE ChooseSelf ----
\* An unbounded CHOOSE equal to itself: CHOOSE is a function of its predicate, so `e = e` is TRUE
\* whatever e is. ChooseOpen has what is not decided.
VARIABLE n
Init == n = 0
Next == n' = n /\ (CHOOSE x : x # n) = (CHOOSE x : x # n)
Self == (CHOOSE x : TRUE) = (CHOOSE x : TRUE)
Never == (CHOOSE x : TRUE) # (CHOOSE x : TRUE)
Not == ~((CHOOSE x : FALSE) # (CHOOSE x : FALSE))
Conj == (CHOOSE x : x # n) = (CHOOSE x : x # n) /\ n = 0
Imp == (CHOOSE x : x = x) = (CHOOSE x : x = x) => n = 0
All == \A i \in {1, 2} : (CHOOSE x : x # i) = (CHOOSE x : x # i)
Cond == IF (CHOOSE x : TRUE) = (CHOOSE x : TRUE) THEN TRUE ELSE FALSE
Tup == <<CHOOSE x : TRUE, n>> = <<CHOOSE x : TRUE, n>>
Rec == [a |-> CHOOSE x : TRUE] = [a |-> CHOOSE x : TRUE]
Nest == (CHOOSE x : (CHOOSE y : TRUE) = (CHOOSE y : TRUE)) = (CHOOSE x : (CHOOSE y : TRUE) = (CHOOSE y : TRUE))
ASSUME (CHOOSE x : TRUE) = (CHOOSE x : TRUE)
====
