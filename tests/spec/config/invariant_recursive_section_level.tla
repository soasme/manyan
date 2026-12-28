---- MODULE invariant_recursive_section_level ----
\* As TLC, every definition of a recursive section has the section's level:
\* Size is an action's, as Keep is, and Short no state predicate. (#867)
EXTENDS Naturals, Sequences
VARIABLE word
RECURSIVE Size(_), Keep(_)
Size(s) == IF s = <<>> THEN 0 ELSE 1 + Size(Tail(s))
Keep(s) == IF s = <<>> THEN word' = word ELSE Keep(Tail(s))
Boot == word = <<>>
Move == IF Size(word) < 2 THEN word' = Append(word, "x") ELSE Keep(<<1, 2>>)
Short == Size(word) < 5
====
INIT Boot
NEXT Move
INVARIANT Short
