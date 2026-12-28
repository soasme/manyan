---- MODULE ZerosBad ----
\* open: Zeros_100
\* The step of the zero-padded label is false, and only it stays open.
EXTENDS Naturals, TLAPS
THEOREM Zeros == 1 = 2
<1>0. 1 = 1
  OBVIOUS
<1>00. 1 = 2
  OBVIOUS
<1> QED
  BY <1>00
====
