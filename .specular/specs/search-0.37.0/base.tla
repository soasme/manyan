-------------------------------- MODULE base --------------------------------
(***************************************************************************)
(* Manyan's search engine (manyan.c at 7f5bcfa80, labelled 0.36.17 in      *)
(* manyan.h and 0.37.0 by the guidance), scan 5 of Specular.               *)
(*                                                                         *)
(* Category A (a coordinator and joined workers over TCP; a check killed   *)
(* and resumed from a file) with a Category B part (forked workers sharing *)
(* a claim table and a batch queue, a pc per process, a split at each CAS, *)
(* and private memory that is a copy taken at fork).                       *)
(*                                                                         *)
(* Five machines, each in its own module, share nothing but this module.   *)
(* The constant Focus picks the one that runs; the others keep their       *)
(* initial state, so a hunt checks one interaction at a time:              *)
(*                                                                         *)
(*  "part"   PartMachine   one part of a level: workers, claims with       *)
(*                         takeover, registers and tallies, worker death,  *)
(*                         pipe handshake, INIT run level, spill, JIT load *)
(*                         (Scenarios 1, 2, 7; Q1, Q5, Q6, Q7)             *)
(*  "dist"   DistMachine   -coordinator and -join: batches, in-order merge,*)
(*                         drop, late join, checkpoint after each batch,   *)
(*                         END/close/reset, kill and -recover (Scenario 3) *)
(*  "run"    RunMachine    levels, the checkpoint's field set, tmp+rename, *)
(*                         kill, -recover, live_prefix and the workers it  *)
(*                         leaves, -continue's output (Scenarios 4, 5)     *)
(*  "store"  StoreMachine  -metadir: let_go, gone_high, a worker's chunk,  *)
(*                         checkpoint_off (Scenario 4, #1441)              *)
(*  "end"    EndMachine    cancel, limits, pause, signals, the two exits   *)
(*                         of check_model (Scenario 6)                     *)
(*                                                                         *)
(* Known drift from tests/tla and from .specular/specs (guidance): the     *)
(* old Workers.tla has no takeover (it does), death, parts, registers; its *)
(* Stop ended a part on any error. This model ends the part for the        *)
(* search's own status (acc.status), as merge_level returns a status       *)
(* (C:32008-32010). Not modelled here: tests/tla_check.py's worker path.   *)
(***************************************************************************)
EXTENDS PartMachine, DistMachine, RunMachine, StoreMachine, EndMachine

CONSTANT Focus      \* "part", "dist", "run", "store" or "end"

vars == <<partVars, distVars, runVars, storeVars, endVars>>

Init == PartInit /\ DistInit /\ RunInit /\ StoreInit /\ EndInit

-----------------------------------------------------------------------------
(* Frames: a machine's action leaves the variables of the others alone. *)

OnlyPart  == UNCHANGED <<distVars, runVars, storeVars, endVars>>
OnlyDist  == UNCHANGED <<partVars, runVars, storeVars, endVars>>
OnlyRun   == UNCHANGED <<partVars, distVars, storeVars, endVars>>
OnlyStore == UNCHANGED <<partVars, distVars, runVars, endVars>>
OnlyEnd   == UNCHANGED <<partVars, distVars, runVars, storeVars>>

\* the steps that react to what exists: never bounded in the MC spec
NextNormal ==
    \/ Focus = "part"  /\ PartNormal /\ OnlyPart
    \/ Focus = "dist"  /\ DistReact /\ OnlyDist
    \/ Focus = "run"   /\ RunReact /\ OnlyRun
    \/ Focus = "store" /\ StoreNext /\ OnlyStore
    \/ Focus = "end"   /\ EndReact /\ OnlyEnd

\* the fault-injection actions: bounded by counters in the MC spec (base.tla only names them)
FaultPart(w) == Focus = "part" /\ WorkerDie(w) /\ OnlyPart
FaultStall(i) == Focus = "dist" /\ Stall(i) /\ OnlyDist
FaultLeave(i) == Focus = "dist" /\ PeerLeaves(i) /\ OnlyDist
FaultSpurious(i) == Focus = "dist" /\ SpuriousDone(i) /\ OnlyDist
FaultCoordKill == Focus = "dist" /\ CoordKill /\ OnlyDist
FaultRunKill == Focus = "run" /\ Kill /\ OnlyRun
FaultRunCkFail == Focus = "run" /\ CkFail /\ OnlyRun
FaultEndCancel == Focus = "end" /\ Cancel /\ OnlyEnd
FaultEndTimeout == Focus = "end" /\ Timeout /\ OnlyEnd
FaultEndSignal == Focus = "end" /\ SignalEnds /\ OnlyEnd
FaultEndSigPipe == Focus = "end" /\ SigPipe /\ OnlyEnd
FaultEndSigBus == Focus = "end" /\ SigBus /\ OnlyEnd

NextFaults ==
    \/ \E w \in Workers : FaultPart(w)
    \/ \E i \in Peers : FaultStall(i) \/ FaultLeave(i) \/ FaultSpurious(i)
    \/ FaultCoordKill \/ FaultRunKill \/ FaultRunCkFail
    \/ FaultEndCancel \/ FaultEndTimeout \/ FaultEndSignal \/ FaultEndSigPipe \/ FaultEndSigBus

Next == NextNormal \/ NextFaults
Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* The invariants of brief section 5, named as there, over the machine that runs. *)

\* Small instances for base.cfg (MC.tla holds the hunts' instances)
MkCase(succ, fp, known, bad, err, dl, view, gate, initSets, invSets, jd) ==
    [succ |-> succ, fp |-> fp, known |-> known, bad |-> bad, err |-> err, deadlock |-> dl, view |-> view,
     gate |-> gate, initSets |-> initSets, invSets |-> invSets, jitDiff |-> jd, depth |-> 1]
Id2 == [s \in {1, 2} |-> s]
BaseCases == {MkCase(<<<<1>>, <<1, 2>>, <<2>>>>, Id2, {}, {}, {}, FALSE, FALSE, FALSE, FALSE, FALSE, {})}
BaseLevels == <<2, 3, 4>>
BaseFields == {"expanded", "regs", "tlc_met", "picked"}
BaseCkFields == BaseFields \cup {"live_checked"}
BaseViolLevels == {2, 3}
BaseDoc == {"ok", "12", "13", "75", "124", "125", "130", "143", "255"}

TypeOK == PartTypeOK /\ DistTypeOK /\ RunTypeOK /\ StoreTypeOK /\ EndTypeOK
================================================================================
