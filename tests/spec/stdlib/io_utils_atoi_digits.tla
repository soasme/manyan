---- MODULE io_utils_atoi_digits ----
\* atoi takes any decimal digit, as TLC's Java does (#829).
EXTENDS IOUtils, TLC, Integers
ASSUME PrintT(<<atoi("٣٢"), atoi("-７१"), atoi("+7"), atoi("-２147483648")>>)
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
