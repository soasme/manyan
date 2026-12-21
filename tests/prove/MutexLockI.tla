---- MODULE MutexLockI ----
\* open:
\* Mutex refines Lock, locked being whether some process is in its
\* critical section.
EXTENDS Mutex
L == INSTANCE Lock WITH locked <- (owner # 0)
THEOREM Refines == Spec => L!Spec
<1> USE DEF Procs
<1>1. Init => L!Init
  BY DEF Init, L!Init
<1>2. Init => Inv
  BY DEF Init, Inv, TypeOK
<1>3. Inv /\ [Next]_vars => Inv'
  BY DEF Inv, TypeOK, Next, Enter, Exit, vars
<1>4. Inv /\ [Next]_vars => [L!Next]_(owner # 0)
  BY DEF Inv, TypeOK, Next, Enter, Exit, vars, L!Next
<1> QED
  BY <1>1, <1>2, <1>3, <1>4 DEF Spec, L!Spec
====
