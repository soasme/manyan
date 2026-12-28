---- MODULE at_least_in_guard ----
\* >= applied to a string in a guard.
EXTENDS Integers
VARIABLE parcel
Start == parcel = {4}
Step == parcel >= 1 /\ UNCHANGED parcel
====
INIT Start
NEXT Step
