---- MODULE MutexLockHeld ----
\* open:
\* As MutexLockI, with what Lock's `locked` stands for a definition of its own:
\* `Held`, so the refinement reads a name `L!$locked` defines.
EXTENDS Mutex
Held == owner # 0
L == INSTANCE Lock WITH locked <- Held
THEOREM Refines == Spec => L!Spec
<1> USE DEF Procs
<1>1. Init => L!Init
  BY DEF Init, L!Init, Held
<1>2. Init => Inv
  BY DEF Init, Inv, TypeOK
<1>3. Inv /\ [Next]_vars => Inv'
  BY DEF Inv, TypeOK, Next, Enter, Exit, vars
<1>4. Inv /\ [Next]_vars => [L!Next]_Held
  BY DEF Inv, TypeOK, Next, Enter, Exit, vars, L!Next, Held
<1> QED
  BY <1>1, <1>2, <1>3, <1>4 DEF Spec, L!Spec
====
