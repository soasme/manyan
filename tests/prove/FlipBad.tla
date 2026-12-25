---- MODULE FlipBad ----
\* Flip with 2 - @, which leaves the set: left open.
\* open: Flips
EXTENDS Integers
VARIABLE chan

Type == chan \in [ack : {0, 1}, rdy : {0, 1}]

Rcv == /\ chan.rdy # chan.ack
       /\ chan' = [chan EXCEPT !.ack = 2 - @]

THEOREM Flips == Type /\ Rcv => Type'
BY DEF Type, Rcv
====
