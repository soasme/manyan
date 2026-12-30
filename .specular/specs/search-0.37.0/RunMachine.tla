------------------------------ MODULE RunMachine ------------------------------
(***************************************************************************)
(* Manyan 0.37.0: the search over levels, with a checkpoint that someone    *)
(* chose the fields of, a kill at any point, -recover, the liveness prefix *)
(* check and the workers it leaves behind, and -continue's reports.        *)
(* Brief Scenario 4 (checkpoint completeness; MC-8, MC-9), Scenario 5      *)
(* (live_prefix, MC-11), Priority Question 4. Category A (a file, a kill). *)
(*                                                                         *)
(* The search's report-relevant variables are the record S, one number per *)
(* field of reset_check (C:53283-53330); a level adds the level's number   *)
(* of states to each. A checkpoint keeps only CkFields (C:33019-33033: the *)
(* Checkpoint struct and its 13 blocks); a recovered run has the rest as   *)
(* reset_check left them, zero. The report of any kill/recover path must   *)
(* be the report of the uninterrupted run (RecoverSame). The model is the  *)
(* cheap check the brief asks for: "fields in S not in the 13 blocks".     *)
(* "C:n" is manyan.c line n at 7f5bcfa80.                                  *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    Levels,       \* the number of states each level expands: a sequence
    Fields,       \* the report-relevant fields (strings); includes "expanded"
    CkFields,     \* the fields the checkpoint writes: Fields (and "live_checked") it keeps
    LiveMin,      \* the first prefix check, 2^20 states (C:42437)
    LiveViolAt,   \* 0: no temporal violation; else the expanded count from which a prefix holds its counterexample
    ViolLevels,   \* -continue: the levels whose expansion prints a violation
    RunWorkers,   \* nworkers: > 1 forks workers inside live_prefix (C:40838, 40936)
    PrefixStops   \* FALSE: the code. TRUE: live_prefix stops the workers it forked (repair of D-26)

NL == Len(Levels)
Zero == [f \in Fields |-> 0]
Add(s, n) == [f \in Fields |-> s[f] + n]

VARIABLES
    rs,           \* the search process: "run", "killed", "ended", "done"
    lv, stage,    \* the level, and its place: expand, live, due, ckw, adv
    S,            \* the search's fields
    lc,           \* live_checked (C:42437, 42382): the size at the last prefix check
    ckpt,         \* the checkpoint file: [has, lv, S, lc]
    tmp, tw,      \* checkpoint.tmp being written, and how much: 0 not begun, 1 body, 2 sum
    out,          \* what stdout has printed of -continue's violations, across processes
    reported,     \* how the check ended: [st, S]
    wForked, warena, usedPerm   \* forked workers, and the arena they were forked in (D-26)

runVars == <<rs, lv, stage, S, lc, ckpt, tmp, tw, out, reported, wForked, warena, usedPerm>>

NoCkpt == [has |-> FALSE, lv |-> 0, S |-> Zero, lc |-> 0]

RunInit ==
    /\ rs = "run" /\ lv = 1 /\ stage = "expand"
    /\ S = Zero /\ lc = 0
    /\ ckpt = NoCkpt /\ tmp = NoCkpt /\ tw = 0
    /\ out = <<>>
    /\ reported = [st |-> "none", S |-> Zero]
    /\ wForked = FALSE /\ warena = "normal" /\ usedPerm = FALSE

\* Whether the prefix check runs after a level that reached n states with the last at lcv (live_watch C:42436)
PrefixDue(n, lcv) == n >= LiveMin /\ n >= 4 * lcv

(* The report of the uninterrupted run, for comparison (the oracle). *)
RECURSIVE RefFrom(_, _, _)
RefFrom(l, s, lcv) ==
    IF l > NL THEN [st |-> IF LiveViolAt > 0 THEN "violation13" ELSE "ok", S |-> s]
    ELSE LET s1 == Add(s, Levels[l])
             n == s1["expanded"]
         IN IF PrefixDue(n, lcv) /\ LiveViolAt > 0 /\ n >= LiveViolAt
            THEN [st |-> "violation13", S |-> s1]
            ELSE RefFrom(l + 1, s1, IF PrefixDue(n, lcv) THEN n ELSE lcv)
Ref == RefFrom(1, Zero, 0)

-----------------------------------------------------------------------------
(* ---- the BFS loop of search() (C:34150-34285) ---- *)

\* A level expanded; workers are forked at the first parallel level and kept (run_level C:31905)
ExpandLevel ==
    /\ rs = "run" /\ stage = "expand" /\ lv <= NL
    /\ S' = Add(S, Levels[lv])
    /\ out' = IF lv \in ViolLevels THEN Append(out, lv) ELSE out
    /\ usedPerm' = (usedPerm \/ (RunWorkers > 1 /\ wForked /\ warena = "perm"))   \* reused workers run with their arena
    /\ IF RunWorkers > 1 /\ ~wForked THEN wForked' = TRUE /\ warena' = "normal" ELSE UNCHANGED <<wForked, warena>>
    /\ stage' = "live"
    /\ UNCHANGED <<rs, lv, lc, ckpt, tmp, tw, reported>>

\* live_watch (C:42422-42440): from 2^20 expanded states, then at each 4 times as many, the check on the prefix
LiveWatch ==
    /\ rs = "run" /\ stage = "live"
    /\ LET n == S["expanded"] IN
       IF PrefixDue(n, lc)
       THEN /\ lc' = n
            /\ IF LiveViolAt > 0 /\ n >= LiveViolAt
               THEN /\ rs' = "ended" /\ reported' = [st |-> "violation13", S |-> S]
                    /\ UNCHANGED <<wForked, warena, stage>>
               ELSE /\ stage' = "due"
                    \* the forks inside tlc_fps_fill / orders_fill (C:40838, 40936), left running unless stopped
                    /\ IF RunWorkers > 1
                       THEN wForked' = ~PrefixStops /\ warena' = "perm"
                       ELSE UNCHANGED <<wForked, warena>>
                    /\ UNCHANGED <<rs, reported>>
       ELSE /\ stage' = "due" /\ UNCHANGED <<lc, rs, reported, wForked, warena>>
    /\ UNCHANGED <<lv, S, ckpt, tmp, tw, out, usedPerm>>

\* checkpoint_due: not yet (C:33157), or begin checkpoint_write (C:33066)
NoCheckpoint ==
    /\ rs = "run" /\ stage = "due"
    /\ stage' = "adv"
    /\ UNCHANGED <<rs, lv, S, lc, ckpt, tmp, tw, out, reported, wForked, warena, usedPerm>>

CkStart ==
    /\ rs = "run" /\ stage = "due"
    /\ tmp' = [has |-> TRUE, lv |-> lv + 1,
               S |-> [f \in Fields |-> IF f \in CkFields THEN S[f] ELSE 0],
               lc |-> IF "live_checked" \in CkFields THEN lc ELSE 0]
    /\ tw' = 0 /\ stage' = "ckw"
    /\ UNCHANGED <<rs, lv, S, lc, ckpt, out, reported, wForked, warena, usedPerm>>

\* the header and the 13 blocks, then the sum (C:33076-33120); each is a stop for a kill
CkBody ==
    /\ rs = "run" /\ stage = "ckw" /\ tw = 0
    /\ tw' = 1
    /\ UNCHANGED <<rs, lv, stage, S, lc, ckpt, tmp, out, reported, wForked, warena, usedPerm>>
CkSum ==
    /\ rs = "run" /\ stage = "ckw" /\ tw = 1
    /\ tw' = 2
    /\ UNCHANGED <<rs, lv, stage, S, lc, ckpt, tmp, out, reported, wForked, warena, usedPerm>>
\* rename(tmp, path): atomic (C:33126)
CkRename ==
    /\ rs = "run" /\ stage = "ckw" /\ tw = 2
    /\ ckpt' = tmp /\ tw' = 0 /\ tmp' = NoCkpt
    /\ stage' = "adv"
    /\ UNCHANGED <<rs, lv, S, lc, out, reported, wForked, warena, usedPerm>>

Advance ==
    /\ rs = "run" /\ stage = "adv"
    /\ lv' = lv + 1 /\ stage' = "expand"
    /\ UNCHANGED <<rs, S, lc, ckpt, tmp, tw, out, reported, wForked, warena, usedPerm>>

\* the final liveness check, and the report: no checkpoint is taken during it (checkpoint_due is called only
\* from the BFS loop and dist_level)
FinalCheck ==
    /\ rs = "run" /\ stage = "expand" /\ lv > NL
    /\ rs' = "done"
    /\ reported' = [st |-> IF LiveViolAt > 0 THEN "violation13" ELSE "ok", S |-> S]
    /\ UNCHANGED <<lv, stage, S, lc, ckpt, tmp, tw, out, wForked, warena, usedPerm>>

-----------------------------------------------------------------------------
(* ---- -recover (C:33194-33320): from the last complete checkpoint, or nothing ---- *)

Recover ==
    /\ rs \in {"killed", "ended255"} /\ ckpt.has
    /\ S' = ckpt.S /\ lc' = ckpt.lc          \* what the file does not hold is as reset_check left it
    /\ lv' = ckpt.lv /\ stage' = "expand" /\ rs' = "run"
    /\ tmp' = NoCkpt /\ tw' = 0
    /\ wForked' = FALSE /\ warena' = "normal"
    /\ UNCHANGED <<ckpt, out, reported, usedPerm>>

\* with no checkpoint a new run starts, as the user does
Restart ==
    /\ rs \in {"killed", "ended255"} /\ ~ckpt.has
    /\ S' = Zero /\ lc' = 0 /\ lv' = 1 /\ stage' = "expand" /\ rs' = "run"
    /\ tmp' = NoCkpt /\ tw' = 0
    /\ wForked' = FALSE /\ warena' = "normal"
    /\ UNCHANGED <<ckpt, out, reported, usedPerm>>

RunExited == rs \in {"done", "ended"} /\ UNCHANGED runVars

-----------------------------------------------------------------------------
(* ---- faults ---- *)

\* SIGKILL, power-off of the process, the host: at any stage, even between the writes of the file
Kill ==
    /\ rs = "run"
    /\ rs' = "killed"
    /\ UNCHANGED <<lv, stage, S, lc, ckpt, tmp, tw, out, reported, wForked, warena, usedPerm>>

\* a short write or a full disk: "cannot write" and stop 255; the last good checkpoint stays (C:33126-33127, 20649)
CkFail ==
    /\ rs = "run" /\ stage = "ckw"
    /\ rs' = "ended255"
    /\ tmp' = NoCkpt /\ tw' = 0
    /\ UNCHANGED <<lv, stage, S, lc, ckpt, out, reported, wForked, warena, usedPerm>>

RunReact == ExpandLevel \/ LiveWatch \/ NoCheckpoint \/ CkStart \/ CkBody \/ CkSum \/ CkRename \/ Advance
            \/ FinalCheck \/ Recover \/ Restart \/ RunExited
RunFaults == Kill \/ CkFail

-----------------------------------------------------------------------------
(* ---- invariants (brief section 5) ---- *)

\* the report projection of any kill/recover path equals the uninterrupted run's
RecoverSame == rs \in {"done", "ended"} => (reported.st = Ref.st /\ reported.S = Ref.S)
\* -continue: every violation was printed by some process (the killed run's output stays)
ContinueCovers == rs \in {"done", "ended"} => \A l \in ViolLevels : \E j \in DOMAIN out : out[j] = l
\* Not stated: that each violation is printed once over the killed run and its recovery. A violation found between
\* the last checkpoint and the kill is printed by both processes: the output of two processes (docs/manual.md:132).

\* workers forked in live_prefix are not the ones of the next levels (D-26)
PrefixWorkersFresh == ~usedPerm
\* a checkpoint file used by -recover is a complete one
CheckpointComplete == ckpt.has => ckpt.S \in [Fields -> Nat]
RunTypeOK == /\ rs \in {"run", "killed", "ended", "ended255", "done"}
             /\ stage \in {"expand", "live", "due", "ckw", "adv"}
             /\ tw \in 0..2
RunEnds == <>(rs \in {"done", "ended"})
RunNeverEnds == rs \notin {"done", "ended"}   \* premise of RunEnds
RunFair == WF_runVars(ExpandLevel) /\ WF_runVars(LiveWatch) /\ WF_runVars(Advance)
           /\ WF_runVars(CkBody) /\ WF_runVars(CkSum) /\ WF_runVars(CkRename) /\ WF_runVars(NoCheckpoint \/ CkStart)
           /\ WF_runVars(FinalCheck) /\ WF_runVars(Recover) /\ WF_runVars(Restart)
================================================================================
