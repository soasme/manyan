\* options: -dfid 5 -workers 1
---- MODULE dfid_no_behavior ----
\* With -dfid, a model of assumptions alone words its initial states as TLC.
EXTENDS Naturals
ASSUME 1 + 1 = 2
====
