---- MODULE Output ----
(***************************************************************************)
(* An output that cannot be written, as on a full disk (#1592), and the    *)
(* exit status. A check writes to standard output, standard error and to   *)
(* files (-dump, -userFile, -result, the counterexample). A write may fail *)
(* at once or, where the file is buffered, only when it is flushed at the  *)
(* close. The check must notice every failure, say which output it was     *)
(* (on standard error, if that still works), and not exit 0; the status of *)
(* an error that the check found stays what it was; a check that wrote     *)
(* everything exits as it did.                                             *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Outputs,       \* "out", "err" and the files
          MaxWrites,
          Verdict,       \* the status the check would exit with: 0, or an error's, such as 12
          Failing,       \* the outputs a full disk may fail
          CheckWrites,   \* the code looks at the result of each write
          CheckClose     \* and of each close, which flushes

VARIABLES wrote,    \* writes made to each output
          latent,   \* the outputs with a failed write that only the close will show
          lost,     \* the outputs that really lost output (the truth)
          noticed,  \* the outputs the check saw fail
          closed,
          phase,    \* "run", "closing", "exit"
          said,     \* the outputs named on standard error
          status

vars == <<wrote, latent, lost, noticed, closed, phase, said, status>>

Init == /\ wrote = [o \in Outputs |-> 0] /\ latent = {} /\ lost = {} /\ noticed = {} /\ closed = {}
        /\ phase = "run" /\ said = {} /\ status = 0

\* A write: it works, or it fails, and the code sees that at once, or only at the close.
Write(o) == /\ phase = "run" /\ wrote[o] < MaxWrites
            /\ wrote' = [wrote EXCEPT ![o] = @ + 1]
            /\ \/ UNCHANGED <<latent, lost, noticed>>
               \/ /\ o \in Failing
                  /\ lost' = lost \cup {o}
                  /\ noticed' = IF CheckWrites THEN noticed \cup {o} ELSE noticed
                  /\ UNCHANGED latent
               \/ /\ o \in Failing
                  /\ latent' = latent \cup {o}
                  /\ lost' = lost \cup {o}
                  /\ UNCHANGED noticed
            /\ UNCHANGED <<closed, phase, said, status>>

Finish == /\ phase = "run" /\ phase' = "closing"
          /\ UNCHANGED <<wrote, latent, lost, noticed, closed, said, status>>

\* A close flushes, and a failed write that was held back shows now; a full disk may also fail the flush itself.
Close(o) == /\ phase = "closing" /\ o \notin closed
            /\ closed' = closed \cup {o}
            /\ \/ /\ o \in latent
                  /\ noticed' = IF CheckClose THEN noticed \cup {o} ELSE noticed
                  /\ UNCHANGED lost
               \/ /\ o \notin latent
                  /\ \/ UNCHANGED <<noticed, lost>>
                     \/ /\ o \in Failing /\ wrote[o] > 0
                        /\ lost' = lost \cup {o}
                        /\ noticed' = IF CheckClose THEN noticed \cup {o} ELSE noticed
            /\ UNCHANGED <<wrote, latent, phase, said, status>>

\* The exit: what failed is said on standard error, if that works, and the status is the error's, or 1.
Exit == /\ phase = "closing" /\ closed = Outputs
        /\ phase' = "exit"
        /\ said' = IF "err" \in lost THEN {} ELSE noticed \ {"err"}
        /\ status' = IF Verdict # 0 THEN Verdict ELSE IF noticed # {} THEN 1 ELSE 0
        /\ UNCHANGED <<wrote, latent, lost, noticed, closed>>

Next == Write("out") \/ (\E o \in Outputs : Write(o) \/ Close(o)) \/ Finish \/ Exit \/ (phase = "exit" /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars

(* Guarantees *)

\* No loss is silent: the check does not exit 0, and says each output that failed, where it can.
Loud == phase = "exit" =>
          /\ lost # {} => status # 0
          /\ ("err" \notin lost) => (lost \ {"err"}) \subseteq said

\* The status of an error found stays; a check that lost nothing exits as it would have.
Keeps == phase = "exit" => (Verdict # 0 => status = Verdict) /\ (lost = {} => status = Verdict)

\* Nothing is said that did not fail.
Truthful == said \subseteq lost

====
