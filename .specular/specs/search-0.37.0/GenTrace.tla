---- MODULE GenTrace ----
(* Makes a trace of the part machine from the model itself, in the format of Trace.tla: it labels each action with
   its name and process and records the post-state fields of instrumentation-spec.md. It validates the wiring of
   Trace.tla (events, fields, wrappers); it is not a trace of manyan.c, which the harness produces. *)
EXTENDS base
VARIABLE hist
gvars == <<vars, hist>>
Snap(name, p, kind) ==
    [name |-> name, p |-> p, kind |-> kind, sp |-> sp', nextB |-> nextB', pc |-> pc'[p], cnt |-> regs'[p].cnt, gate |-> regs'[p].gate,
     sviewCnt |-> [w \in Workers |-> sview'[w].cnt], accAdded |-> Len(acc'.added), accStatus |-> acc'.status,
     accGen |-> acc'.generated, si |-> si', sb |-> sb', printedTotal |-> IF printed'.on THEN printed'.total ELSE -1, exit |-> exitSt']
G(name, p, act) == act /\ OnlyPart /\ hist' = Append(hist, Snap(name, p, "-"))
SuccKind(p) == IF pc'[p] = "spin" THEN "spin"
               ELSE IF idx'[p] # idx[p] THEN (IF k[p] > Len(Succ(p, idx[p])) THEN "end" ELSE "giveup")
               ELSE found'[p][Len(found'[p])].kind
GInit == Init /\ hist = <<>>
GNext ==
    \/ G("InitInvariant", Search, InitInvariant) \/ G("InitFork", Search, InitFork) \/ G("InitTallies", Search, InitTallies)
    \/ G("FpSpill", Search, FpSpill) \/ G("JitLoad", Search, JitLoad)
    \/ G("RunLevelPrologue", Search, RunLevelPrologue) \/ G("AliveCheck", Search, AliveCheck) \/ G("WriteX", Search, WriteX)
    \/ G("Merge", Search, Merge) \/ G("Stop", Search, Stop) \/ G("WorkerSaid", Search, WorkerSaid) \/ G("Finished", Search, Finished)
    \/ \E p \in Procs :
         \/ G("Take", p, Take(p)) \/ G("NextState", p, NextState(p)) \/ G("SpinOwn", p, SpinOwn(p))
         \/ G("Settle1", p, Settle1(p)) \/ G("Settle2", p, Settle2(p))
         \/ (Successor(p) /\ OnlyPart /\ hist' = Append(hist, Snap("Successor", p, SuccKind(p))))
    \/ \E w \in Workers : G("EndBatches", w, EndBatches(w)) \/ G("WorkerWake", w, WorkerWake(w)) \/ G("TalliesOut", w, TalliesOut(w))
                          \/ G("TalliesWait", w, TalliesWait(w))
    \/ (Exited /\ OnlyPart /\ UNCHANGED hist)
GSpec == GInit /\ [][GNext]_gvars
NotDone == sp # "exited"
====
