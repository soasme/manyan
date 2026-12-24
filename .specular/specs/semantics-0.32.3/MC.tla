--------------------------------- MODULE MC ---------------------------------
(***************************************************************************)
(* Model checking of base: what the specification under check chooses to   *)
(* do is bounded (reads, assignments, regions, checks, errors, states); the *)
(* steps the code takes by itself are not.                                 *)
(***************************************************************************)
EXTENDS base

CONSTANTS
    ReadForms,     \* the expressions formulas read, a subset of Forms
    MaxRead, MaxFast, MaxError, MaxLet, MaxAssign, MaxRegion, MaxCheck, MaxFp, MaxExpand, MaxLive

VARIABLE cnt       \* how many of each so far

mcvars == <<vars, cnt>>

Limit == [read |-> MaxRead, fast |-> MaxFast, error |-> MaxError, let |-> MaxLet,
          assign |-> MaxAssign, region |-> MaxRegion, check |-> MaxCheck, fp |-> MaxFp,
          expand |-> MaxExpand, live |-> MaxLive]

(* A bounded choice of the specification under check. *)
Choice(k) == /\ runs = "Eval" /\ cnt[k] < Limit[k]
             /\ cnt' = [cnt EXCEPT ![k] = @ + 1]
             /\ UNCHANGED <<svars, runs>>

MCReadBegin          == Choice("read") /\ (\E e \in ReadForms : ReadBegin(e))
MCFastBegin          == Choice("fast") /\ FastBegin
MCEvalError          == Choice("error") /\ EvalError
MCLetEnter           == Choice("let") /\ LetEnter
MCGenAssign          == Choice("assign") /\ (\E x \in Vars, v \in Vals : GenAssign(x, v))
MCRegionOpen         == Choice("region") /\ (\E k \in {"bind", "quant"} : RegionOpen(k))
MCCheckList          == Choice("check") /\ CheckList
MCCheckActions       == Choice("check") /\ CheckActions
MCFingerprint        == Choice("fp") /\ phase # "live" /\ Fingerprint
MCExpandOne          == Choice("expand") /\ (\E s \in [Vars -> Vals] : ExpandOne(s))
MCRealSuccessors     == Choice("live") /\ (\E s \in [Vars -> Vals] : RealSuccessors(s))

(* What the evaluator then does by itself. *)
Own == runs = "Eval" /\ UNCHANGED <<svars, runs, cnt>>

MCForceHit           == Own /\ ForceHit
MCForceBegin         == Own /\ ForceBegin
MCForceEnd           == Own /\ ForceEnd
MCDeclValue          == Own /\ DeclValue
MCFrVar              == Own /\ FrVar
MCEvConst            == Own /\ EvConst
MCMkLambda           == Own /\ MkLambda
MCFcnInFull          == Own /\ FcnInFull
MCFcnInFullEnd       == Own /\ FcnInFullEnd
MCApplyParts         == Own /\ ApplyParts
MCFastInterp         == Own /\ FastInterp
MCFastInterpEnd      == Own /\ FastInterpEnd
MCFastApply          == Own /\ FastApply
MCFastApplyEnd       == Own /\ FastApplyEnd
MCApplyPartsEnd      == Own /\ ApplyPartsEnd
MCLambdaMemoHit      == Own /\ LambdaMemoHit
MCLambdaApply        == Own /\ LambdaApply
MCLambdaFast         == Own /\ LambdaFast
MCLambdaFastEnd      == Own /\ LambdaFastEnd
MCLambdaInterp       == Own /\ LambdaInterp
MCLambdaEnd          == Own /\ LambdaEnd
MCWholeBegin         == Own /\ WholeBegin
MCWholeIsMade        == Own /\ WholeIsMade
MCRealizeLambda      == Own /\ RealizeLambda
MCRealizeLambdaEnd   == Own /\ RealizeLambdaEnd
MCEvalPrimed         == Own /\ EvalPrimed
MCEvalPrimedEnd      == Own /\ EvalPrimedEnd
MCFastPrimed         == Own /\ FastPrimed
MCFastPrimedEnd      == Own /\ FastPrimedEnd
MCStateDefHit        == Own /\ StateDefHit
MCStateDefMiss       == Own /\ StateDefMiss
MCStateDefEnd        == Own /\ StateDefEnd
MCFrKeptHit          == Own /\ FrKeptHit
MCFrKeptMiss         == Own /\ FrKeptMiss
MCFrKeptEnd          == Own /\ FrKeptEnd
MCSubstitutionHit    == Own /\ SubstitutionHit
MCSubstitutionMiss   == Own /\ SubstitutionMiss
MCSubstitutionEnd    == Own /\ SubstitutionEnd
MCReadEnd            == Own /\ ReadEnd
MCReplayRead         == Own /\ ReplayRead
MCReplayEnd          == Own /\ ReplayEnd
MCFastEnd            == Own /\ FastEnd
MCLetExit            == Own /\ LetExit
MCGenUnassign        == Own /\ GenUnassign
MCRegionClose        == Own /\ RegionClose
MCEmitEnd            == Own /\ EmitEnd
MCCheckEnd           == Own /\ CheckEnd
MCArenaReset         == Own /\ ArenaReset
MCGeneratedAgain     == Own /\ GeneratedAgain
MCRealFingerprint    == Own /\ phase = "live" /\ Fingerprint
MCRealSuccessorsEnd  == Own /\ RealSuccessorsEnd
MCEmit               == Own /\ Emit
MCRealEmit           == Own /\ RealEmit
MCHoldsInReset       == Own /\ HoldsInReset

(* The search: its models are finite, so there is nothing to bound. *)
Srch == runs = "Search" /\ UNCHANGED <<evars, runs, cnt>>

MCPermutationGroup   == Srch /\ PermutationGroup
MCUseParts           == Srch /\ UseParts
MCInitEmit           == Srch /\ InitEmit
MCInitEnd            == Srch /\ InitEnd
MCExpandState        == Srch /\ ExpandState
MCNextEmitKnown      == Srch /\ NextEmitKnown
MCNextEmitOutside    == Srch /\ NextEmitOutside
MCNextEmitFound      == Srch /\ NextEmitFound
MCNextEmitNew        == Srch /\ NextEmitNew
MCSearchEnd          == Srch /\ SearchEnd
MCSimStep            == Srch /\ SimStep
MCSimEnd             == Srch /\ SimEnd
MCLiveViolated       == Srch /\ LiveViolated
MCLassoBegin         == Srch /\ LassoBegin
MCLassoStep          == Srch /\ LassoStep

MCInit == Init /\ cnt = [k \in DOMAIN Limit |-> 0]
MCNext ==
    \/ MCReadBegin \/ MCFastBegin \/ MCEvalError \/ MCLetEnter \/ MCGenAssign
    \/ MCRegionOpen \/ MCCheckList \/ MCCheckActions \/ MCFingerprint \/ MCExpandOne
    \/ MCRealSuccessors
    \/ MCForceHit \/ MCForceBegin \/ MCForceEnd \/ MCDeclValue \/ MCFrVar \/ MCEvConst
    \/ MCMkLambda \/ MCFcnInFull \/ MCFcnInFullEnd \/ MCApplyParts \/ MCFastInterp
    \/ MCFastInterpEnd \/ MCFastApply \/ MCFastApplyEnd
    \/ MCApplyPartsEnd \/ MCLambdaMemoHit \/ MCLambdaApply \/ MCLambdaFast
    \/ MCLambdaFastEnd \/ MCLambdaInterp \/ MCLambdaEnd \/ MCWholeBegin
    \/ MCWholeIsMade \/ MCRealizeLambda \/ MCRealizeLambdaEnd \/ MCEvalPrimed
    \/ MCEvalPrimedEnd \/ MCFastPrimed \/ MCFastPrimedEnd \/ MCStateDefHit
    \/ MCStateDefMiss \/ MCStateDefEnd \/ MCFrKeptHit \/ MCFrKeptMiss \/ MCFrKeptEnd
    \/ MCSubstitutionHit \/ MCSubstitutionMiss \/ MCSubstitutionEnd \/ MCReadEnd
    \/ MCReplayRead \/ MCReplayEnd \/ MCFastEnd \/ MCLetExit \/ MCGenUnassign
    \/ MCRegionClose \/ MCEmitEnd \/ MCCheckEnd \/ MCArenaReset \/ MCGeneratedAgain
    \/ MCRealFingerprint \/ MCRealSuccessorsEnd
    \/ MCEmit \/ MCRealEmit \/ MCHoldsInReset
    \/ MCPermutationGroup \/ MCUseParts \/ MCInitEmit \/ MCInitEnd \/ MCExpandState
    \/ MCNextEmitKnown \/ MCNextEmitOutside \/ MCNextEmitFound \/ MCNextEmitNew
    \/ MCSearchEnd \/ MCSimStep \/ MCSimEnd \/ MCLiveViolated \/ MCLassoBegin
    \/ MCLassoStep
MCSpec == MCInit /\ [][MCNext]_mcvars

-----------------------------------------------------------------------------
(* Bodies of bindings, for BodyOf *)

X == "x"
NoBodies   == [b \in {} |-> Const]
\* D-1: a function that reads x; and one that reads x' (repro/main-1/ARG)
BodyClosure == [g |-> Fcn(Var(X))]
BodyClosurePrimed == [g |-> Fcn(Prime(Var(X)))]
\* a closure through a definition, and one whose value another binding is
BodyClosureDef == [g |-> Fcn(Def(X)), h |-> App("g")]
\* a chain of plain bindings (CR-2), beside one that reads no state
BodyChain == [a |-> Var(X), b |-> Bnd("a"), k |-> Const]
\* values found by compiled code (CR-1)
BodyCompiled == [s |-> Sub(X), l |-> Lit(Var(X))]
BodyKept == [a |-> Var(X), b |-> Bnd("a"), g |-> Fcn(Var(X)), k |-> Const]
BodyPlain == [a |-> Var(X), k |-> Const]

With(fs) == fs \cup {Prime(f) : f \in fs}
FormsClosure  == With({App("g"), Whole("g")})
FormsApply    == With({App("g")})
FormsPrimedClosure == {App("g"), Whole("g")}
FormsNested   == With({App("g"), Bnd("h")})
FormsChain    == With({Bnd("a"), Bnd("b"), Bnd("k")})
FormsCompiled == With({Bnd("s"), Bnd("l")})
FormsKept     == With({Bnd("a"), Bnd("b"), Bnd("k"), App("g")})
FormsPlain    == With({Bnd("a"), Bnd("k"), Var(X)})
FormsCache    == With({Def(X), Sub(X), Lit(Def(X))})
FormsKeptDefs == With({Def(X), Sub(X)})
FormsApplied  == {Lit(Def(X)), Def(X)}
FormsAbort    == With({Def(X)}) \cup {Lit(Def(X))}
FormsDef      == With({Def(X)})
FormsBase     == {App("g"), Prime(Def(X)), Sub(X)}
BodyAll       == [a |-> Var(X), g |-> Fcn(Def(X))]

-----------------------------------------------------------------------------
(* Models for the search *)

Fun(s, f(_)) == [x \in s |-> f(x)]
Blank == [procs |-> <<"a">>, nonmodel |-> {}, slots |-> 0, moves |-> <<>>, inits |-> <<>>,
          bad |-> {}, badActs |-> {}, cut |-> {}, cutActs |-> {}, gens |-> {}, args |-> 1,
          view |-> "none", as |-> "invariant", fair |-> FALSE, strict |-> FALSE,
          deadlock |-> FALSE, sim |-> 0, walk |-> 0]

St(f, w) == [f |-> f, w |-> w]
ABC == {"a", "b", "c"}
AB  == {"a", "b"}
Zero(s) == [x \in s |-> 0]
Perms(s) == {p \in [s -> s] : {p[x] : x \in s} = s}
Swap == [x \in AB |-> IF x = "a" THEN "b" ELSE "a"]
Rot  == [x \in ABC |-> IF x = "a" THEN "b" ELSE IF x = "b" THEN "c" ELSE "a"]

RECURSIVE SeqOf(_)
SeqOf(s) == IF s = {} THEN <<>> ELSE LET x == CHOOSE y \in s : TRUE IN <<x>> \o SeqOf(s \ {x})
Mv(act, who, from, to) == [act |-> act, who |-> who, from |-> from, to |-> to]

(* Two holders of a value of {a, b, c}, every start, and three processes that
   move alike: both symmetric whatever SYMMETRY is *)
Holders == [Blank EXCEPT !.procs = <<"a", "b", "c">>, !.slots = 2,
                         !.inits = SeqOf({St(Zero(ABC), w) : w \in [1..2 -> ABC]})]
Movers  == [Blank EXCEPT !.procs = <<"a", "b", "c">>, !.slots = 0,
                         !.moves = <<Mv("A", ABC, 0, 1), Mv("B", ABC, 1, 2)>>,
                         !.inits = <<St(Zero(ABC), <<>>)>>]
(* Mutual exclusion lost: its invariant is symmetric, one step is not *)
Leaning == [Movers EXCEPT !.moves = <<Mv("A", {"a"}, 0, 1), Mv("B", ABC, 1, 2), Mv("C", {"b"}, 0, 2)>>,
                          !.bad = {St(f, <<>>) : f \in {g \in [ABC -> 0..2] : \E x, y \in ABC : x # y /\ g[x] = 2 /\ g[y] = 2}}]
Same(x, y) == St(Zero(ABC), [i \in 1..2 |-> IF i = 1 THEN x ELSE y])
(* repro/live-1, V and W: an invariant that is not symmetric *)
OneHolder == [Blank EXCEPT !.procs = <<"a", "b", "c">>, !.slots = 1,
                           !.inits = SeqOf({St(Zero(ABC), w) : w \in [1..1 -> ABC]}),
                           !.bad = {St(Zero(ABC), <<"b">>)}]

(* Every set of permutations of three values that TLC applies: args is 0, as
   where SYMMETRY's body names another definition. Over model values; and
   where one value is not one, which TLC refuses (MC-6, CR-3) *)
Sweep(o) == {[b EXCEPT !.gens = g, !.args = 0, !.nonmodel = o] :
                b \in {Holders, Movers}, g \in SUBSET Perms(ABC)}
SymmetryModels == Sweep({}) \cup {[Leaning EXCEPT !.gens = g, !.args = 0] : g \in {{}, {Rot}, Perms(ABC)}}
SymmetryValues == Sweep({"c"})
(* sets TLC drops, with specifications that lean on it (D-25) *)
DroppedModels ==
    {[b EXCEPT !.gens = {p}, !.args = 1] : b \in {Leaning, OneHolder, Holders}, p \in Perms(ABC)}

(* repro/live-2, and the same graph under a view (MC-7) *)
Round == [Blank EXCEPT !.procs = <<"a", "b">>,
                       !.moves = <<Mv("A", AB, 0, 1), Mv("B", AB, 1, 2), Mv("C", AB, 2, 0)>>,
                       !.inits = <<St(Zero(AB), <<>>)>>,
                       !.walk = 6]
LassoModels ==
    {[Round EXCEPT !.gens = Perms(AB), !.strict = s] : s \in BOOLEAN}
    \cup {Round}
    \cup {[Round EXCEPT !.view = "w", !.walk = 3]}

(* repro/live-8: a counter, cut or not, checked in each way (MC-8). From 5 it
   goes back to 0, so that the specification always goes on. *)
Counter == [Blank EXCEPT !.moves = <<Mv("Low", {"a"}, 0, 1), Mv("Low", {"a"}, 1, 2), Mv("Mid", {"a"}, 2, 3),
                                     Mv("High", {"a"}, 3, 4), Mv("High", {"a"}, 4, 5), Mv("Back", {"a"}, 5, 0)>>,
                         !.inits = <<St([x \in {"a"} |-> 0], <<>>)>>, !.deadlock = TRUE]
CountAt(q) == {St([x \in {"a"} |-> n], <<>>) : n \in q}
RoutingModels ==
    {[Counter EXCEPT !.as = r[1], !.bad = r[2], !.badActs = r[3], !.fair = f, !.strict = s,
                     !.cut = c[1], !.cutActs = c[2], !.sim = n] :
        r \in {<<"invariant", CountAt({1}), {}>>, <<"property", CountAt({1}), {}>>,
               <<"property", CountAt({3}), {}>>, <<"property", {}, {"Low"}>>, <<"property", {}, {}>>},
        f \in BOOLEAN, s \in BOOLEAN,
        c \in {<<{}, {}>>, <<CountAt(3..5), {}>>, <<{}, {"High"}>>},
        n \in {0, 3}}

(* A little of each, for MC.cfg *)
BaselineModels ==
    {[Holders EXCEPT !.gens = Perms(ABC)], [Movers EXCEPT !.gens = Perms(ABC)], Movers,
     [Round EXCEPT !.gens = Perms(AB)], Round, Counter,
     [Counter EXCEPT !.cut = CountAt(3..5), !.as = "property", !.fair = TRUE, !.strict = TRUE],
     [Counter EXCEPT !.sim = 3], [Counter EXCEPT !.bad = CountAt({2})]}
OneModel == {Counter}

-----------------------------------------------------------------------------
(* CONSTRAINT: nothing is read while Init is generated, so that what is found
   needs a closure's copy of the states (made_in), which none has there. *)
AfterInit == phase = "init" => cnt.read = 0

Eval_ == runs = "Eval"
Search_ == runs = "Search"
MCReadIsDenotation    == ReadIsDenotation
MCKeptOnlyIfConstant  == KeptOnlyIfConstant
MCHitIsRecompute      == HitIsRecompute
MCPermHoldIsRecompute == PermHoldIsRecompute
MCNoDanglingValue     == NoDanglingValue
MCAbortRestores       == AbortRestores
MCEvalStructure       == EvalTypeOK /\ RegionsNest /\ IdleIsClean
MCEveryClassRepresented      == Search_ => EveryClassRepresented
MCDroppedSetHasNoEffect      == Search_ => DroppedSetHasNoEffect
MCStepLabelTrue              == Search_ => StepLabelTrue
MCReachableViolationReported == Search_ => ReachableViolationReported
MCSearchStructure == Search_ => /\ SearchTypeOK /\ KeptOnce /\ KeptIsFound /\ KeptInModel
                                /\ EdgesAreSteps
=============================================================================
