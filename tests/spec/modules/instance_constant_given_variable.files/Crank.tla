---- MODULE Crank ----
EXTENDS Naturals
CONSTANT teeth
VARIABLE angle
Turn == angle' = angle + teeth
====
