---- MODULE name_taken_not_bound ----
\* As SANY: a parameter or bound name already taken is an error and not
\* bound, so its uses are the other's; a recursive operator defined at a
\* wrong LET/IN level is then defined as any other, beside its declaration;
\* an illegal label's expression is left unresolved.
\* (make fuzz-lint-oracle seeds 1213 and 1214.)
RECURSIVE x(_)
y(a) == 1
F(x) == x
G == \A y \in {1} : y
H == LET x(a) == 1 IN LET x == 2 IN x
I == lab :: Unknown
x(a) == a
====
