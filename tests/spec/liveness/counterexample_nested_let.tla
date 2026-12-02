---- MODULE counterexample_nested_let ----
\* A liveness counterexample through an action of nested LETs: each is
\* evaluated once as the behavior is found again, not twice per level (#46).
VARIABLE x
Init == x = 0
Done == x = 1 /\ x' = 1
Step == x = 0 /\ x' = 1 /\
  LET a0 == x
      a1 == <<a0, a0>>[1]
      a2 == <<a1, a1>>[1]
      a3 == <<a2, a2>>[1]
      a4 == <<a3, a3>>[1]
      a5 == <<a4, a4>>[1]
      a6 == <<a5, a5>>[1]
      a7 == <<a6, a6>>[1]
      a8 == <<a7, a7>>[1]
      a9 == <<a8, a8>>[1]
      a10 == <<a9, a9>>[1]
      a11 == <<a10, a10>>[1]
      a12 == <<a11, a11>>[1]
      a13 == <<a12, a12>>[1]
      a14 == <<a13, a13>>[1]
      a15 == <<a14, a14>>[1]
      a16 == <<a15, a15>>[1]
      a17 == <<a16, a16>>[1]
      a18 == <<a17, a17>>[1]
      a19 == <<a18, a18>>[1]
      a20 == <<a19, a19>>[1]
      a21 == <<a20, a20>>[1]
      a22 == <<a21, a21>>[1]
      a23 == <<a22, a22>>[1]
      a24 == <<a23, a23>>[1]
      a25 == <<a24, a24>>[1]
      a26 == <<a25, a25>>[1]
      a27 == <<a26, a26>>[1]
      a28 == <<a27, a27>>[1]
      a29 == <<a28, a28>>[1]
      a30 == <<a29, a29>>[1]
      a31 == <<a30, a30>>[1]
      a32 == <<a31, a31>>[1]
  IN a32 = 0
Next == Step \/ Done
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == <>(x = 2)
====
SPECIFICATION Spec
PROPERTY Prop
