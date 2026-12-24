---- MODULE InstEnabledI ----
\* What InstEnabled instantiates.
VARIABLE x

CanStep == ENABLED (x' = x)
====
