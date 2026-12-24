------------------------------- MODULE Trace -------------------------------
(***************************************************************************)
(* Replays a trace of the instrumented evaluator or search against base.   *)
(*                                                                         *)
(* The code traced is one thread, so a trace is a line of events and one   *)
(* cursor walks it, though the target is Category B: there is no overlap   *)
(* of intervals to resolve. Each event is one action of base, which is     *)
(* called as it is; the fields are in instrumentation-spec.md.             *)
(*                                                                         *)
(* The first line is no event: it says which machine runs and with what.    *)
(***************************************************************************)
EXTENDS base, Json, IOUtils

JsonFile ==
    IF "JSON" \in DOMAIN IOEnv THEN IOEnv.JSON
    ELSE "../traces/trace.ndjson"

Lines    == ndJsonDeserialize(JsonFile)
Config   == Lines[1]
TraceLog == SubSeq(Lines, 2, Len(Lines))

ToSet(s) == {s[i] : i \in 1..Len(s)}

-----------------------------------------------------------------------------
(* The constants, from the first line *)

IsEval == Config.runs = "Eval"
TraceComponents     == {Config.runs}
TraceVars           == IF IsEval THEN ToSet(Config.vars) ELSE {"x"}
TraceVals           == IF IsEval THEN ToSet(Config.vals) ELSE {0}
TraceBindings       == IF IsEval THEN ToSet(Config.bindings) ELSE {}
TraceBodyOf         == IF IsEval THEN [b \in TraceBindings |-> Config.bodies[b]] ELSE <<>>
TracePermBindings   == IF IsEval THEN ToSet(Config.permBindings) ELSE {}
TraceInfiniteDomain == IsEval /\ Config.infiniteDomain
TraceCoverage       == IsEval /\ Config.coverage
TraceSimulating     == IsEval /\ Config.simulating

StateOf(st) == [f |-> [x \in ToSet(Config.model.procs) |-> st.f[x]],
                w |-> [i \in 1..Len(st.w) |-> st.w[i]]]
States(s)   == {StateOf(s[i]) : i \in 1..Len(s)}
FcnOf(p)    == [x \in DOMAIN p |-> p[x]]

TraceModel ==
    LET c == Config.model IN
    [procs |-> c.procs, nonmodel |-> ToSet(c.nonmodel), slots |-> c.slots,
     moves |-> [i \in 1..Len(c.moves) |->
                  [act |-> c.moves[i].act, who |-> ToSet(c.moves[i].who),
                   from |-> c.moves[i].from, to |-> c.moves[i].to]],
     inits |-> [i \in 1..Len(c.inits) |-> StateOf(c.inits[i])],
     bad |-> States(c.bad), badActs |-> ToSet(c.badActs),
     cut |-> States(c.cut), cutActs |-> ToSet(c.cutActs),
     gens |-> {FcnOf(c.gens[i]) : i \in 1..Len(c.gens)}, args |-> c.args,
     view |-> c.view, as |-> c.as, fair |-> c.fair, strict |-> c.strict,
     deadlock |-> c.deadlock, sim |-> c.sim, walk |-> c.walk]
NoModel == [procs |-> <<"p">>]
TraceModels == IF IsEval THEN {NoModel} ELSE {TraceModel}

-----------------------------------------------------------------------------
VARIABLE l            \* the next event

L == TraceLog[l]
IsEvent(name) == l <= Len(TraceLog) /\ L.event = name
Consume == l' = l + 1

(* What can be seen of a value: a number, -1 for NULL, -3 for a function not
   written out, -4 for freed memory. *)
Shown(a) == IF a = 0 THEN -1
            ELSE IF ~LiveAddr(a) THEN -4
            ELSE IF Cell(a).k = "clo" THEN -3 ELSE Deref(a)
Shows(cells) == [x \in Vars |-> Shown(cells[x])]

(* A binding as force leaves it: "none" not kept, "constant", "state", or
   "copied" with the state's values. *)
MarkOf(b) == IF bind[b].v = 0 THEN "none"
             ELSE IF bind[b].stateful = 0 THEN "constant"
             ELSE IF bind[b].has THEN "copied" ELSE "state"
MadeOf(a) == Cell(a).has
FpHit(x)  == cache.fp[x].ok /\ cache.fp[x].addr = ToHash[x]

(* fast_holds' region as compiled code is left: "none", "kept" or "dropped" *)
ClosedAs(tries) == LET i == CHOOSE i \in tries : \A j \in tries : j <= i IN
                   IF ~InHoldsRegion(SubSeq(stk, 1, i - 1)) THEN "none"
                   ELSE IF stk[i - 1].kept THEN "kept" ELSE "dropped"

(* The registers after each event of the evaluator *)
Registers ==
    [shifted |-> reg.shifted, level |-> reg.level, genInit |-> reg.genInit,
     keep |-> reg.keep, fast |-> reg.fast, regions |-> NRegions,
     cur |-> Shows(CellsAt(reg.cur)), next |-> Shows(CellsAt(reg.next))]
ValidateRegisters == /\ Registers' = L.s
                     /\ phase' # "idle" => reg'.arena = L.arena   \* idle, the model has none

(* After each event of the search *)
Counts == [nstates |-> Len(seen), at |-> at, left |-> Len(todo), verdict |-> verdict,
           nedges |-> IF at \in 1..Len(edges) THEN Len(edges[at]) ELSE 0]
ValidateCounts == Counts' = L.s

(* The successor next_emit is given and the action that made it *)
ESays == /\ step = "search" /\ todo # <<>>
         /\ E[3] = StateOf(L.st) /\ ActOf(E) = L.act /\ E[2] = L.who

-----------------------------------------------------------------------------
(* The evaluator. The action comes before the checks of its fields: its guards
   are what makes them defined. *)

TraceForceHit ==
    /\ IsEvent("ForceHit")
    /\ ForceHit
    /\ ctl.e.x = L.b
    /\ Shown(ctl.a)' = L.v
    /\ ValidateRegisters
    /\ Consume

TraceForceBegin ==
    /\ IsEvent("ForceBegin")
    /\ ForceBegin
    /\ ctl.e.x = L.b
    /\ ValidateRegisters
    /\ Consume

TraceForceEnd ==
    /\ IsEvent("ForceEnd")
    /\ ForceEnd
    /\ Top.b = L.b
    /\ Shown(ctl.a) = L.v
    /\ \E b \in {L.b} : MarkOf(b)' = L.mark        \* L.b itself would be primed
    /\ ValidateRegisters
    /\ Consume

TraceDeclValue ==
    /\ IsEvent("DeclValue")
    /\ DeclValue
    /\ ctl.e.x = L.x
    /\ Shown(ctl.a)' = L.v
    /\ ValidateRegisters
    /\ Consume

TraceFrVar ==
    /\ IsEvent("FrVar")
    /\ FrVar
    /\ ctl.e.x = L.x
    /\ Shown(ctl.a)' = L.v
    /\ ValidateRegisters
    /\ Consume

TraceMkLambda ==
    /\ IsEvent("MkLambda")
    /\ MkLambda
    /\ MadeOf(ctl.a)' = L.made
    /\ ValidateRegisters
    /\ Consume

TraceFcnInFull ==
    /\ IsEvent("FcnInFull")
    /\ FcnInFull
    /\ ValidateRegisters
    /\ Consume

TraceFcnInFullEnd ==
    /\ IsEvent("FcnInFullEnd")
    /\ FcnInFullEnd
    /\ Shown(ctl.a)' = L.v
    /\ ValidateRegisters
    /\ Consume

TraceApplyParts ==
    /\ IsEvent("ApplyParts")
    /\ ApplyParts
    /\ ValidateRegisters
    /\ Consume

TraceFastInterp ==
    /\ IsEvent("FastInterp")
    /\ FastInterp
    /\ ValidateRegisters
    /\ Consume

TraceFastInterpEnd ==
    /\ IsEvent("FastInterpEnd")
    /\ FastInterpEnd
    /\ Shown(ctl.a) = L.v
    /\ ValidateRegisters
    /\ Consume

TraceFastApply ==
    /\ IsEvent("FastApply")
    /\ FastApply
    /\ ValidateRegisters
    /\ Consume

TraceFastApplyEnd ==
    /\ IsEvent("FastApplyEnd")
    /\ FastApplyEnd
    /\ (ctl.m = "apply")' = L.lazy
    /\ ValidateRegisters
    /\ Consume

TraceApplyPartsEnd ==
    /\ IsEvent("ApplyPartsEnd")
    /\ ApplyPartsEnd
    /\ (ctl.m = "apply")' = L.lazy
    /\ ValidateRegisters
    /\ Consume

TraceLambdaMemoHit ==
    /\ IsEvent("LambdaMemoHit")
    /\ LambdaMemoHit
    /\ Shown(ctl.a)' = L.v
    /\ ValidateRegisters
    /\ Consume

TraceLambdaApply ==
    /\ IsEvent("LambdaApply")
    /\ LambdaApply
    /\ MadeElsewhere(Cell(ctl.a)) = L.elsewhere
    /\ ValidateRegisters
    /\ Consume

TraceLambdaFast ==
    /\ IsEvent("LambdaFast")
    /\ LambdaFast
    /\ ValidateRegisters
    /\ Consume

TraceLambdaFastEnd ==
    /\ IsEvent("LambdaFastEnd")
    /\ LambdaFastEnd
    /\ Shown(ctl.a) = L.v
    /\ ValidateRegisters
    /\ Consume

TraceLambdaInterp ==
    /\ IsEvent("LambdaInterp")
    /\ LambdaInterp
    /\ ValidateRegisters
    /\ Consume

TraceLambdaEnd ==
    /\ IsEvent("LambdaEnd")
    /\ LambdaEnd
    /\ Shown(ctl.a) = L.v
    /\ ValidateRegisters
    /\ Consume

TraceWholeBegin ==
    /\ IsEvent("WholeBegin")
    /\ WholeBegin
    /\ ValidateRegisters
    /\ Consume

TraceRealizeLambda ==
    /\ IsEvent("RealizeLambda")
    /\ RealizeLambda
    /\ ValidateRegisters
    /\ Consume

TraceRealizeLambdaEnd ==
    /\ IsEvent("RealizeLambdaEnd")
    /\ RealizeLambdaEnd
    /\ (ctl.a' = Top.clo) = L.inplace
    /\ Shown(ctl.a)' = L.v
    /\ ValidateRegisters
    /\ Consume

TraceEvalPrimed ==
    /\ IsEvent("EvalPrimed")
    /\ EvalPrimed
    /\ ValidateRegisters
    /\ Consume

TraceEvalPrimedEnd ==
    /\ IsEvent("EvalPrimedEnd")
    /\ EvalPrimedEnd
    /\ ValidateRegisters
    /\ Consume

TraceFastPrimed ==
    /\ IsEvent("FastPrimed")
    /\ FastPrimed
    /\ (ctl.m = "eval")' = L.entered
    /\ ValidateRegisters
    /\ Consume

TraceFastPrimedEnd ==
    /\ IsEvent("FastPrimedEnd")
    /\ FastPrimedEnd
    /\ ValidateRegisters
    /\ Consume

TraceStateDefHit ==
    /\ IsEvent("StateDefHit")
    /\ StateDefHit
    /\ ctl.e.x = L.x
    /\ Shown(ctl.a)' = L.v
    /\ ValidateRegisters
    /\ Consume

TraceStateDefMiss ==
    /\ IsEvent("StateDefMiss")
    /\ StateDefMiss
    /\ ctl.e.x = L.x
    /\ DefBypass = L.bypass
    /\ ValidateRegisters
    /\ Consume

TraceStateDefEnd ==
    /\ IsEvent("StateDefEnd")
    /\ StateDefEnd
    /\ Top.x = L.x
    /\ Shown(ctl.a) = L.v
    /\ ValidateRegisters
    /\ Consume

TraceFrKeptHit ==
    /\ IsEvent("FrKeptHit")
    /\ FrKeptHit
    /\ ctl.e.x = L.x
    /\ Shown(ctl.a)' = L.v
    /\ ValidateRegisters
    /\ Consume

TraceFrKeptMiss ==
    /\ IsEvent("FrKeptMiss")
    /\ FrKeptMiss
    /\ ctl.e.x = L.x
    /\ ValidateRegisters
    /\ Consume

TraceFrKeptEnd ==
    /\ IsEvent("FrKeptEnd")
    /\ FrKeptEnd
    /\ Top.x = L.x
    /\ Shown(ctl.a)' = L.v
    /\ ValidateRegisters
    /\ Consume

TraceSubstitutionHit ==
    /\ IsEvent("SubstitutionHit")
    /\ SubstitutionHit
    /\ ctl.e.x = L.x
    /\ Shown(ctl.a)' = L.v
    /\ ValidateRegisters
    /\ Consume

TraceSubstitutionMiss ==
    /\ IsEvent("SubstitutionMiss")
    /\ SubstitutionMiss
    /\ ctl.e.x = L.x
    /\ SubBypass = L.bypass
    /\ ValidateRegisters
    /\ Consume

TraceSubstitutionEnd ==
    /\ IsEvent("SubstitutionEnd")
    /\ SubstitutionEnd
    /\ Top.x = L.x
    /\ Shown(ctl.a)' = L.v
    /\ ValidateRegisters
    /\ Consume

TraceReadBegin ==
    /\ IsEvent("ReadBegin")
    /\ ReadBegin(L.e)
    /\ ValidateRegisters
    /\ Consume

TraceReadEnd ==
    /\ IsEvent("ReadEnd")
    /\ ReadEnd
    /\ Shown(ctl.a) = L.v
    /\ ctl.a = 0 => ClosedAs(Tries) = L.region
    /\ ValidateRegisters
    /\ Consume

TraceReplayRead ==
    /\ IsEvent("ReplayRead")
    /\ ReplayRead
    /\ Head(Top.left) = L.e
    /\ ValidateRegisters
    /\ Consume

TraceFastBegin ==
    /\ IsEvent("FastBegin")
    /\ FastBegin
    /\ ValidateRegisters
    /\ Consume

TraceFastEnd ==
    /\ IsEvent("FastEnd")
    /\ FastEnd
    /\ ClosedAs(Tries) = L.region
    /\ ValidateRegisters
    /\ Consume

TraceEvalError ==
    /\ IsEvent("EvalError")
    /\ EvalError
    /\ ClosedAs(Tries) = L.region
    /\ ValidateRegisters
    /\ Consume

TraceLetEnter ==
    /\ IsEvent("LetEnter")
    /\ LetEnter
    /\ ValidateRegisters
    /\ Consume

TraceLetExit ==
    /\ IsEvent("LetExit")
    /\ LetExit
    /\ ValidateRegisters
    /\ Consume

TraceGenAssign ==
    /\ IsEvent("GenAssign")
    /\ GenAssign(L.x, L.v)
    /\ ValidateRegisters
    /\ Consume

TraceGenUnassign ==
    /\ IsEvent("GenUnassign")
    /\ GenUnassign
    /\ Top.x = L.x
    /\ ValidateRegisters
    /\ Consume

TraceRegionOpen ==
    /\ IsEvent("RegionOpen")
    /\ RegionOpen(L.kind)
    /\ ValidateRegisters
    /\ Consume

TraceRegionClose ==
    /\ IsEvent("RegionClose")
    /\ RegionClose
    /\ Top.kept = L.kept
    /\ ValidateRegisters
    /\ Consume

TraceEmit ==
    /\ IsEvent("Emit")
    /\ Emit
    /\ Shows(arr.st)' = L.st
    /\ ValidateRegisters
    /\ Consume

TraceEmitEnd ==
    /\ IsEvent("EmitEnd")
    /\ EmitEnd
    /\ ValidateRegisters
    /\ Consume

TraceCheckList ==
    /\ IsEvent("CheckList")
    /\ CheckList
    /\ ValidateRegisters
    /\ Consume

TraceCheckActions ==
    /\ IsEvent("CheckActions")
    /\ CheckActions
    /\ ValidateRegisters
    /\ Consume

TraceCheckEnd ==
    /\ IsEvent("CheckEnd")
    /\ CheckEnd
    /\ ValidateRegisters
    /\ Consume

TraceFingerprint ==
    /\ IsEvent("Fingerprint")
    /\ Fingerprint
    /\ [x \in Vars |-> FpHit(x)] = L.hit
    /\ Shows(ToHash) = L.st
    /\ ValidateRegisters
    /\ Consume

TraceExpandOne ==
    /\ IsEvent("ExpandOne")
    /\ ExpandOne(L.st)
    /\ ValidateRegisters
    /\ Consume

TraceArenaReset ==
    /\ IsEvent("ArenaReset")
    /\ ArenaReset
    /\ ValidateRegisters
    /\ Consume

TraceRealSuccessors ==
    /\ IsEvent("RealSuccessors")
    /\ RealSuccessors(L.st)
    /\ ValidateRegisters
    /\ Consume

TraceRealEmit ==
    /\ IsEvent("RealEmit")
    /\ RealEmit
    /\ Shows(stk[1].found[Len(stk[1].found)])' = L.st
    /\ ValidateRegisters
    /\ Consume

TraceGeneratedAgain ==
    /\ IsEvent("GeneratedAgain")
    /\ GeneratedAgain
    /\ ValidateRegisters
    /\ Consume

TraceRealSuccessorsEnd ==
    /\ IsEvent("RealSuccessorsEnd")
    /\ RealSuccessorsEnd
    /\ Top.kept = L.kept
    /\ ValidateRegisters
    /\ Consume

TraceHoldsInReset ==
    /\ IsEvent("HoldsInReset")
    /\ HoldsInReset
    /\ ValidateRegisters
    /\ Consume

-----------------------------------------------------------------------------
(* The search *)

TracePermutationGroup ==
    /\ IsEvent("PermutationGroup")
    /\ PermutationGroup
    /\ Cardinality(group)' = L.n
    /\ ValidateCounts
    /\ Consume

TraceUseParts ==
    /\ IsEvent("UseParts")
    /\ UseParts
    /\ route' = [box |-> L.box, act |-> L.act]
    /\ ValidateCounts
    /\ Consume

TraceInitEmit ==
    /\ IsEvent("InitEmit")
    /\ InitEmit
    /\ Head(todo)[3] = StateOf(L.st)
    /\ ValidateCounts
    /\ Consume

TraceInitEnd ==
    /\ IsEvent("InitEnd")
    /\ InitEnd
    /\ ValidateCounts
    /\ Consume

TraceExpandState ==
    /\ IsEvent("ExpandState")
    /\ ExpandState
    /\ seen'[at'].st = StateOf(L.st)
    /\ ValidateCounts
    /\ Consume

TraceNextEmitKnown ==
    /\ IsEvent("NextEmitKnown")
    /\ NextEmitKnown
    /\ ESays
    /\ ValidateCounts
    /\ Consume

TraceNextEmitOutside ==
    /\ IsEvent("NextEmitOutside")
    /\ NextEmitOutside
    /\ ESays
    /\ ValidateCounts
    /\ Consume

TraceNextEmitFound ==
    /\ IsEvent("NextEmitFound")
    /\ NextEmitFound
    /\ ESays
    /\ ValidateCounts
    /\ Consume

TraceNextEmitNew ==
    /\ IsEvent("NextEmitNew")
    /\ NextEmitNew
    /\ ESays
    /\ ValidateCounts
    /\ Consume

TraceSearchEnd ==
    /\ IsEvent("SearchEnd")
    /\ SearchEnd
    /\ ValidateCounts
    /\ Consume

TraceSimStep ==
    /\ IsEvent("SimStep")
    /\ SimStep
    /\ seen'[at'].st = StateOf(L.st)
    /\ ValidateCounts
    /\ Consume

TraceSimEnd ==
    /\ IsEvent("SimEnd")
    /\ SimEnd
    /\ ValidateCounts
    /\ Consume

TraceLiveViolated ==
    /\ IsEvent("LiveViolated")
    /\ LiveViolated
    /\ ValidateCounts
    /\ Consume

TraceLassoBegin ==
    /\ IsEvent("LassoBegin")
    /\ LassoBegin
    /\ LastSt' = StateOf(L.st)
    /\ ValidateCounts
    /\ Consume

TraceLassoStep ==
    /\ IsEvent("LassoStep")
    /\ LassoStep
    /\ LastSt' = StateOf(L.st)
    /\ m.moves[lasso'[Len(lasso')].act[1]].act = L.act
    /\ lasso'[Len(lasso')].act[2] = L.who
    /\ lasso'[Len(lasso')].back = L.back
    /\ ValidateCounts
    /\ Consume

-----------------------------------------------------------------------------
(* Steps without an event. Each is the only step the evaluator can take where
   it is enabled, so none adds a branch: a constant evaluated, a function
   already written out used whole, and the end of a replayed formula, which is
   the code after the last read. *)
Silent ==
    /\ l <= Len(TraceLog)
    /\ EvConst \/ WholeIsMade \/ ReplayEnd
    /\ UNCHANGED l

(* flip, the order of hashes, is a free choice of SearchInit: the trace has it,
   or a behavior with the other order would be left unmatched. *)
TraceInit == Init /\ l = 1 /\ (IsEval \/ flip = Config.flip)

TraceEval ==
    \/ TraceForceHit \/ TraceForceBegin \/ TraceForceEnd \/ TraceDeclValue
    \/ TraceFrVar \/ TraceMkLambda \/ TraceFcnInFull \/ TraceFcnInFullEnd
    \/ TraceApplyParts \/ TraceFastInterp \/ TraceFastInterpEnd
    \/ TraceFastApply \/ TraceFastApplyEnd \/ TraceApplyPartsEnd \/ TraceLambdaMemoHit
    \/ TraceLambdaApply \/ TraceLambdaFast \/ TraceLambdaFastEnd \/ TraceLambdaInterp
    \/ TraceLambdaEnd \/ TraceWholeBegin \/ TraceRealizeLambda \/ TraceRealizeLambdaEnd
    \/ TraceEvalPrimed \/ TraceEvalPrimedEnd \/ TraceFastPrimed \/ TraceFastPrimedEnd
    \/ TraceStateDefHit \/ TraceStateDefMiss \/ TraceStateDefEnd \/ TraceFrKeptHit
    \/ TraceFrKeptMiss \/ TraceFrKeptEnd \/ TraceSubstitutionHit
    \/ TraceSubstitutionMiss \/ TraceSubstitutionEnd \/ TraceReadBegin \/ TraceReadEnd
    \/ TraceReplayRead \/ TraceFastBegin \/ TraceFastEnd \/ TraceEvalError
    \/ TraceLetEnter \/ TraceLetExit \/ TraceGenAssign \/ TraceGenUnassign
    \/ TraceRegionOpen \/ TraceRegionClose \/ TraceEmit \/ TraceEmitEnd
    \/ TraceCheckList \/ TraceCheckActions \/ TraceCheckEnd \/ TraceFingerprint
    \/ TraceExpandOne \/ TraceArenaReset \/ TraceRealSuccessors \/ TraceRealEmit
    \/ TraceGeneratedAgain \/ TraceRealSuccessorsEnd \/ TraceHoldsInReset

TraceSearch ==
    \/ TracePermutationGroup \/ TraceUseParts \/ TraceInitEmit \/ TraceInitEnd
    \/ TraceExpandState \/ TraceNextEmitKnown \/ TraceNextEmitOutside
    \/ TraceNextEmitFound \/ TraceNextEmitNew \/ TraceSearchEnd \/ TraceSimStep
    \/ TraceSimEnd \/ TraceLiveViolated \/ TraceLassoBegin \/ TraceLassoStep

TraceNext ==
    \/ runs = "Eval" /\ (TraceEval \/ Silent) /\ UNCHANGED <<svars, runs>>
    \/ runs = "Search" /\ TraceSearch /\ UNCHANGED <<evars, runs>>

TraceSpec == TraceInit /\ [][TraceNext]_<<l, vars>> /\ WF_<<l, vars>>(TraceNext)

TraceView == <<l, vars>>

TraceMatched == <>(l > Len(TraceLog))

TraceAlias == [l |-> l, event |-> IF l <= Len(TraceLog) THEN L ELSE [event |-> "end"],
               ctl |-> ctl, reg |-> reg, stk |-> stk, bind |-> bind, obs |-> obs,
               step |-> step, at |-> at, seen |-> seen, verdict |-> verdict]
=============================================================================
