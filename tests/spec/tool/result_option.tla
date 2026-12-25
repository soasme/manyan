---- MODULE result_option ----
\* The result file is closed as the check ends, and forgotten: test-again
\* checks twice in one process. (soasme/manyan#522)
\* options: -result result.json
\* oracle options: -workers 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
====
INIT Init
NEXT Next
