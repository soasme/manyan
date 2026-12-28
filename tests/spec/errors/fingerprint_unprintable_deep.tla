---- MODULE fingerprint_unprintable_deep ----
\* A successor past the initial states whose value TLC can neither fingerprint
\* nor print: it fails to find it again, fails to print it in saying so, and
\* reports that as any error of the step, exit 75 (#868).
VARIABLE x
Init == x = 0
Next == x' = IF x = 0 THEN 1 ELSE {1, "a"}
====
INIT Init
NEXT Next
