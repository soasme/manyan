---- MODULE Flip ----
\* A field of a record set {0, 1} flipped by 1 - @: `grind` splits on which it
\* is, and evaluates the difference in each case.
EXTENDS Integers
VARIABLE chan

Type == chan \in [ack : {0, 1}, rdy : {0, 1}]

Rcv == /\ chan.rdy # chan.ack
       /\ chan' = [chan EXCEPT !.ack = 1 - @]

THEOREM Flips == Type /\ Rcv => Type'
BY DEF Type, Rcv
====
