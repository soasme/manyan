------------------------------- MODULE base -------------------------------
(*
 * Manyan 0.38.0 (753bdfa89), scan 6: the base specification.
 *
 * Category B (concurrent / fork-based runtime) with a Category A overlay for
 * -coordinator / -join / -partitions.  The model is one module per subsystem,
 * each citing manyan.c / manyan-cli.c lines on every action:
 *
 *   Graph.tla       the abstract checked model (states, Next, partition owner)
 *   Partitions.tla  Scenario 1: -partitions exchange, termination, peer failure
 *   FpStop.tla      Scenario 2: -fpstop stop, checkpoint, -recover
 *   Workers.tla     Scenarios 3+4: claims, intern slots, dead workers, EINTR,
 *                   cancel, limits, the pause prompt
 *   Memwatch.tla    Scenario 5: the Linux memory watcher
 *   Tlasm.tla       Scenario 6: tlasm install and lock protocol
 *
 * The subsystems are independent state machines over disjoint variables
 * (they share no state in the code either: a checking process, its workers,
 * tlasm).  `Subsystems` selects which ones run; a subsystem that is not
 * selected stays at its initial state, so a hunt configuration explores one
 * subsystem's interleavings without the product of the others.
 *
 * Scenario 7 (output errors, option handling, -backend-pin) is deliberately not
 * modelled (brief 3.2); brief-coverage.md says where it is tested instead.
 *)
EXTENDS Partitions, FpStop, Workers, Memwatch, Tlasm

CONSTANT Subsystems     \* subset of {"part", "fp", "wk", "mw", "tl"}

vars == <<ptVars, fpVars, wkVars, mwVars, tlVars>>

\* the variables of the other subsystems stay as they are
Not(x) == CASE x = "part" -> <<fpVars, wkVars, mwVars, tlVars>>
            [] x = "fp"   -> <<ptVars, wkVars, mwVars, tlVars>>
            [] x = "wk"   -> <<ptVars, fpVars, mwVars, tlVars>>
            [] x = "mw"   -> <<ptVars, fpVars, wkVars, tlVars>>
            [] x = "tl"   -> <<ptVars, fpVars, wkVars, mwVars>>

Init == PtInit /\ FpInit /\ WkInit /\ MwInit /\ TlInit

PartSteps == "part" \in Subsystems /\ PtNext      /\ UNCHANGED <<fpVars, wkVars, mwVars, tlVars>>
PartFault == "part" \in Subsystems /\ PtFault     /\ UNCHANGED <<fpVars, wkVars, mwVars, tlVars>>
FpSteps   == "fp"   \in Subsystems /\ FpNext      /\ UNCHANGED <<ptVars, wkVars, mwVars, tlVars>>
FpFaults  == "fp"   \in Subsystems /\ FpFault     /\ UNCHANGED <<ptVars, wkVars, mwVars, tlVars>>
WkSteps   == "wk"   \in Subsystems /\ WkNext      /\ UNCHANGED <<ptVars, fpVars, mwVars, tlVars>>
WkFaults  == "wk"   \in Subsystems /\ WkFault     /\ UNCHANGED <<ptVars, fpVars, mwVars, tlVars>>
MwSteps   == "mw"   \in Subsystems /\ MwNext      /\ UNCHANGED <<ptVars, fpVars, wkVars, tlVars>>
TlSteps   == "tl"   \in Subsystems /\ TlNext      /\ UNCHANGED <<ptVars, fpVars, wkVars, mwVars>>
TlCrashes == "tl"   \in Subsystems /\ (\E p \in TlProcs : TlCrash(p)) /\ UNCHANGED <<ptVars, fpVars, wkVars, mwVars>>

Next == PartSteps \/ PartFault \/ FpSteps \/ FpFaults \/ WkSteps \/ WkFaults \/ MwSteps \/ TlSteps \/ TlCrashes

Spec == Init /\ [][Next]_vars
=============================================================================
