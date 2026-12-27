------------------------------ MODULE EuclidExBad ------------------------------
\* open: thm1_12
\* Euclid's algorithm with a wrong step, y := y * x for y := y - x: GCD(x, y * x) is x, not GCD(x, y) (GCD(2, 3) = 1,
\* GCD(2, 6) = 2), so the invariant is not kept (<1>2). Its other steps hold: that GCD(x, y) = GCD(M, N) of
\* x = M and y = N reads x and y where GCD is applied.
EXTENDS GCD, TLAPS
-----------------------------------------------------------------------------
CONSTANTS M, N
ASSUME MNPosInt == 
    /\ M \in Nat \ {0}
    /\ N \in Nat \ {0}
(*******************************************************************
--algorithm Euclid {
  variables x = M, y = N ;
  { while (x # y) { if (x < y) { y := y * x }
                    else       { x := x - y }
                  };
  }
}
 *******************************************************************)
\* BEGIN TRANSLATION
VARIABLES x, y, pc

vars == << x, y, pc >>

Init == (* Global variables *)
        /\ x = M
        /\ y = N
        /\ pc = "Lbl_1"

Lbl_1 == /\ pc = "Lbl_1"
         /\ IF x # y
               THEN /\ IF x < y
                          THEN /\ y' = y * x
                               /\ x' = x
                          ELSE /\ x' = x - y
                               /\ y' = y
                    /\ pc' = "Lbl_1"
               ELSE /\ pc' = "Done"
                    /\ UNCHANGED << x, y >>

Next == Lbl_1 \* Allow infinite stuttering to prevent deadlock on termination.
           \/ (pc = "Done" /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION
-----------------------------------------------------------------------------
PartialCorrectness ==
    (pc = "Done") => (x = y)

TypeOK == 
    /\ x \in Nat \ {0}
    /\ y \in Nat \ {0}

Inv == 
    /\ TypeOK
    /\ GCD(x, y) = GCD(M, N)
    /\ (pc = "Done") => (x = y)
-----------------------------------------------------------------------------
THEOREM Spec => []PartialCorrectness
<1>1. Init => Inv
  BY MNPosInt DEF Init, Inv, TypeOK 
<1>2. Inv /\ [Next]_vars => Inv'
  BY MNPosInt DEF Inv, TypeOK, Next, Lbl_1, vars
<1>3. Inv => PartialCorrectness
  BY MNPosInt DEF Inv, TypeOK, PartialCorrectness
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL DEF Spec
=============================================================================
