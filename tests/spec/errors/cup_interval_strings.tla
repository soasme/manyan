---- MODULE cup_interval_strings ----
\* S \cup T of S written as a set, which TLC has not normalized: it seeks
\* T's elements in it by equality, and a tuple does not compare with a
\* function over strings there (FcnRcdValue.equals).
EXTENDS TLC
ASSUME PrintT({<<0, 1>>} \cup {[x \in {"a", "b"} |-> 0]})
====
