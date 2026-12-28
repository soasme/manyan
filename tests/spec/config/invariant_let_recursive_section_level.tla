---- MODULE invariant_let_recursive_section_level ----
\* A LET's recursive section, too: one level for its definitions. (#867)
EXTENDS Naturals, Sequences
VARIABLE word
Boot == word = <<>>
Move == Len(word) < 2 /\ word' = Append(word, "x")
Short == LET RECURSIVE Size(_), Keep(_)
             Size(s) == IF s = <<>> THEN 0 ELSE 1 + Size(Tail(s))
             Keep(s) == IF s = <<>> THEN word' = word ELSE Keep(Tail(s))
         IN Size(word) < 5
====
INIT Boot
NEXT Move
INVARIANT Short
CHECK_DEADLOCK FALSE
