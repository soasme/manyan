---- MODULE MutexLock ----
\* open:
\* Mutex refines a lock: Locked, whether some process is in its critical
\* section, set and cleared in turn.
EXTENDS Mutex
Locked == owner # 0
LInit == ~Locked
LNext == (~Locked /\ Locked') \/ (Locked /\ ~Locked')
LSpec == LInit /\ [][LNext]_Locked
THEOREM Refines == Spec => LSpec
<1> USE DEF Procs
<1>1. Init => LInit
  BY DEF Init, LInit, Locked
<1>2. Init => Inv
  BY DEF Init, Inv, TypeOK
<1>3. Inv /\ [Next]_vars => Inv'
  BY DEF Inv, TypeOK, Next, Enter, Exit, vars
<1>4. Inv /\ [Next]_vars => [LNext]_Locked
  BY DEF Inv, TypeOK, Next, Enter, Exit, vars, LNext, Locked
<1> QED
  BY <1>1, <1>2, <1>3, <1>4 DEF Spec, LSpec
====
