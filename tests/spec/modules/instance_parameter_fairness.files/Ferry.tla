---- MODULE Ferry ----
EXTENDS Naturals
CONSTANT Routes
VARIABLE dock
Moored == dock = "north"
Sail == dock' \in Routes[dock]
RECURSIVE Visit(_, _)
Visit(seen, n) == IF n = 0 THEN seen
                  ELSE Visit(seen \cup UNION {Routes[d] : d \in seen}, n - 1)
====
