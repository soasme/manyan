---- MODULE Cell ----
EXTENDS Naturals
CONSTANT Limit
VARIABLE cell
Init == cell = 0
Up == cell < Limit /\ cell' = cell + 1
Down(by) == cell >= by /\ cell' = cell - by
AtMost == cell <= Limit
====
