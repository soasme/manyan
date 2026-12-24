------------------------------- MODULE Search -------------------------------
(***************************************************************************)
(* Manyan's breadth-first search and what it hands to the liveness check:  *)
(* SYMMETRY and VIEW (Scenario 3), constraints, and the engine each part   *)
(* of a property is sent to (Scenario 4).                                  *)
(*                                                                         *)
(* All line numbers are of manyan.c at 2cfff049 (0.32.3).                  *)
(*                                                                         *)
(* The search is one thread and takes a state's successors in the order    *)
(* the actions are written, so it has no choices of its own. The choices   *)
(* are the model it is given (m), the order of hashes, a simulation's      *)
(* steps and the lasso the liveness check settles on.                      *)
(*                                                                         *)
(* The brief takes SYMMETRY's permutations as given. The code does not:    *)
(* permutation_group (:18835) closes them under composition. The model     *)
(* follows the code, so a set of bijections of model values is always      *)
(* applied as a group. What remains is a set TLC drops (D-25) and maps     *)
(* whose keys are not all model values (CR-3).                             *)
(*                                                                         *)
(* A model m is a record:                                                  *)
(*   procs     sequence of the values SYMMETRY may move, as \E takes them  *)
(*   nonmodel  those that are not model values                             *)
(*   slots     how many variables hold one of them                         *)
(*   moves     sequence of [act, who, from, to]: process s of who goes     *)
(*             from f[s] = from to f[s] = to by action act(s)              *)
(*   inits     the initial states, a sequence                              *)
(*   bad       the states where P is false                                 *)
(*   badActs   the actions [][A]_v forbids                                 *)
(*   cut       the states CONSTRAINT keeps out                             *)
(*   cutActs   the actions ACTION_CONSTRAINT keeps out                     *)
(*   gens      SYMMETRY's set, {} for none; args, how many parts its       *)
(*             definition's body has                                       *)
(*   view      "none", "f" or "w": what VIEW keeps                         *)
(*   as        "invariant": INVARIANT P; "property": PROPERTY []P and      *)
(*             [][A]_v                                                     *)
(*   fair      the specification has WF_v(Next)                            *)
(*   strict, deadlock    -strict, CHECK_DEADLOCK                           *)
(*   sim       0, or -simulate's -depth                                    *)
(*   walk      the longest counterexample to print, 0 for none             *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS Models      \* the models to explore

VARIABLES
    m,          \* the model
    step,       \* the search's stage
    group,      \* symmetry[], what permutation_group made of SYMMETRY
    flip,       \* the order the hashes have
    route,      \* use_parts: the list each part of the property is on
    seen,       \* the states kept, in order: [st, fp]
    edges,      \* state_edges: for each state its steps, <<to, action>>
    at,         \* expanding
    todo,       \* the successors of it not yet emitted
    found,      \* every state generated, kept or not: for the invariants
    taken,      \* every action seen on a step: for the invariants
    nsteps,     \* a simulation's steps
    verdict,    \* what is reported
    lasso       \* the steps printed: [from, to, act]

svars == <<m, step, group, flip, route, seen, edges, at, todo, found, taken, nsteps, verdict, lasso>>

-----------------------------------------------------------------------------
Range(s) == {s[i] : i \in 1..Len(s)}
S == Range(m.procs)

(* The steps from st in the order gen makes them: action by action, and in
   each the bindings of \E s. A step is <<move, s, state>>. *)
RECURSIVE StepsFrom(_, _, _)
StepsFrom(st, i, j) ==
    IF i > Len(m.moves) THEN <<>>
    ELSE IF j > Len(m.procs) THEN StepsFrom(st, i + 1, 1)
    ELSE LET mv == m.moves[i]
             s == m.procs[j]
             rest == StepsFrom(st, i, j + 1) IN
         IF s \in mv.who /\ st.f[s] = mv.from
         THEN <<<<i, s, [st EXCEPT !.f[s] = mv.to]>>>> \o rest
         ELSE rest
Steps(st) == StepsFrom(st, 1, 1)

ActOf(e) == m.moves[e[1]].act      \* the action of a step

-----------------------------------------------------------------------------
(* Permutations *)

(* permute, :18774-18782: only a model value is looked up *)
Permute(v, p) == IF v \in S \ m.nonmodel /\ v \in DOMAIN p THEN p[v] ELSE v

(* permute_value (:18785-18822) and permuted_hashes (:18910) on a state's
   values. Neither asks whether p is one to one: a function's image has a
   pair for each of its keys, two with one key where p maps two to one, and
   its hash is the sum of its pairs'. So what is at y is the bag of the values
   that come there, written as a sum of powers: at most three keys. *)
RECURSIVE Power(_)
Power(n) == IF n = 0 THEN 1 ELSE 4 * Power(n - 1)
RECURSIVE BagAt(_, _, _, _)
BagAt(st, p, y, i) ==
    IF i > Len(m.procs) THEN 0
    ELSE BagAt(st, p, y, i + 1) + IF Permute(m.procs[i], p) = y THEN Power(st.f[m.procs[i]]) ELSE 0
PermuteState(st, p) ==
    [f |-> [y \in S |-> BagAt(st, p, y, 1)],
     w |-> [i \in 1..m.slots |-> Permute(st.w[i], p)]]

(* perm_compose, :18825-18837: q then p, without fixed points *)
Compose(p, q) ==
    LET to(x) == Permute(Permute(x, q), p)
        dom == {x \in DOMAIN p \cup DOMAIN q : to(x) # x} IN
    [x \in dom |-> to(x)]

Identity == [x \in {} |-> x]

(* permutation_group, :18842-18867: from the identity, which is not put in
   unless some composition gives it *)
RECURSIVE Generate(_)
Generate(g) ==
    LET more == {Compose(p, q) : p \in m.gens, q \in g \cup {Identity}} IN
    IF more \subseteq g THEN g ELSE Generate(g \cup more)

(* Orders of images: 1 by value, for vcmp; -1 its reverse; and others, by a
   sum that follows no order of values, as a hash does. Which one the hashes
   have shows only where p is not one to one. *)
IndexOf(v) == CHOOSE i \in 1..Len(m.procs) : m.procs[i] = v
Digits(st) == [i \in 1..Len(m.procs) |-> st.f[m.procs[i]]] \o
              [i \in 1..m.slots |-> IndexOf(st.w[i])]
RECURSIVE Mix(_, _)
Mix(s, k) == IF s = <<>> THEN k ELSE (Mix(Tail(s), k) * (31 + 2 * k) + Head(s) * 7 + 1) % 10007
RECURSIVE Before(_, _)      \* the last digit first
Before(s, t) == LET n == Len(s) IN
                IF n = 0 THEN TRUE
                ELSE s[n] < t[n] \/ (s[n] = t[n] /\ Before(SubSeq(s, 1, n - 1), SubSeq(t, 1, n - 1)))
Leq(x, y, order) ==
    LET s == Digits(x) t == Digits(y) IN
    IF order = 1 THEN Before(s, t)
    ELSE IF order = -1 THEN Before(t, s)
    ELSE Mix(s, order) < Mix(t, order) \/ (Mix(s, order) = Mix(t, order) /\ Before(s, t))
Orders == {1, -1, 22}     \* 22: one that merges some images over such a p and not others

Least(sts, order) == CHOOSE x \in sts : \A y \in sts : Leq(x, y, order)

Images(st) == {PermuteState(st, p) : p \in group}

ViewOf(st) == IF m.view = "f" THEN [f |-> st.f, w |-> <<>>] ELSE [f |-> <<>>, w |-> st.w]

(* fingerprint, :19005-19045. With a view, the view of the least of st and
   its permutations, by value; else the least hash over the permutations,
   st itself among them only if the group has the identity. *)
Fp(st) ==
    IF m.view # "none" THEN ViewOf(Least(Images(st) \cup {PermuteState(st, Identity)}, 1))
    ELSE IF group = {} THEN st
    ELSE Least(Images(st), flip)

IsKept(fp) == \E i \in 1..Len(seen) : seen[i].fp = fp
KeptAt(fp) == CHOOSE i \in 1..Len(seen) : seen[i].fp = fp

-----------------------------------------------------------------------------
(* The configuration *)

SearchInit ==
    /\ m \in Models
    /\ step = "symmetry"
    /\ group = {}
    /\ flip \in Orders
    /\ (m.gens = {} \/ m.view # "none" => flip = 1)
    /\ route = [box |-> "none", act |-> "none"]
    /\ seen = <<>> /\ edges = <<>> /\ at = 0 /\ todo = <<>>
    /\ found = {} /\ taken = {} /\ nsteps = 0
    /\ verdict = "running" /\ lasso = <<>>

(* :33182-33205. The set TLC drops is only warned of (:32885). *)
PermutationGroup ==
    /\ step = "symmetry"
    /\ group' = Generate({})
    /\ step' = "parts"
    /\ UNCHANGED <<m, flip, route, seen, edges, at, todo, found, taken, nsteps, verdict, lasso>>

(* use_parts, :32459-32486 *)
UseParts ==
    /\ step = "parts"
    /\ LET temporal == m.strict /\ m.fair IN                   \* :32480 `fair`
       route' = IF m.as = "invariant" THEN [box |-> "check", act |-> "none"]      \* :33134-33149
                ELSE [box |-> IF temporal THEN "temporal" ELSE "check",
                      act |-> IF temporal THEN "temporal" ELSE "check"]
    /\ step' = "init"
    /\ todo' = [i \in 1..Len(m.inits) |-> <<0, "", m.inits[i]>>]
    /\ UNCHANGED <<m, group, flip, seen, edges, at, found, taken, nsteps, verdict, lasso>>

-----------------------------------------------------------------------------
(* Emission *)

BadState(st) == route.box = "check" /\ st \in m.bad
BadStep(e)   == route.act = "check" /\ ActOf(e) \in m.badActs
InModel(st)  == st \notin m.cut                       \* check_list(constraints)
StepIn(e)    == ActOf(e) \notin m.cutActs             \* check_actions(action_constraints)

Keep(st) == /\ seen' = Append(seen, [st |-> st, fp |-> Fp(st)])
            /\ edges' = Append(edges, <<>>)

(* add_edge, :26513-26521: the first action that takes the step is kept *)
WithEdge(es, i, to, e) ==
    IF \E k \in 1..Len(es[i]) : es[i][k][1] = to THEN es
    ELSE [es EXCEPT ![i] = Append(@, <<to, <<e[1], e[2]>>>>)]

Stop(v) == verdict' = v /\ step' = "end"

(* init_emit, :26750-26777 *)
InitEmit ==
    /\ step = "init" /\ todo # <<>>
    /\ LET st == Head(todo)[3] IN
       /\ found' = found \cup {st}
       /\ todo' = Tail(todo)
       /\ IF InModel(st) /\ ~IsKept(Fp(st)) THEN Keep(st) ELSE UNCHANGED <<seen, edges>>
       /\ IF BadState(st) /\ (InModel(st) => ~IsKept(Fp(st)))   \* one kept before is not checked, :26764
          THEN Stop("invariant") ELSE UNCHANGED <<verdict, step>>
    /\ UNCHANGED <<m, group, flip, route, at, taken, nsteps, lasso>>

InitEnd ==
    /\ step = "init" /\ todo = <<>>
    /\ step' = IF m.sim > 0 THEN "sim" ELSE "search"
    /\ at' = 0
    /\ UNCHANGED <<m, group, flip, route, seen, edges, todo, found, taken, nsteps, verdict, lasso>>

(* expand_one, :28231: the next state in the order they were kept *)
ExpandState ==
    /\ step = "search" /\ todo = <<>> /\ at < Len(seen)
    /\ at' = at + 1
    /\ todo' = Steps(seen[at + 1].st)
    /\ IF todo' = <<>> /\ m.deadlock THEN Stop("deadlock")            \* :28261
       ELSE UNCHANGED <<verdict, step>>
    /\ UNCHANGED <<m, group, flip, route, seen, edges, found, taken, nsteps, lasso>>

(* next_emit, :27075-27170, on the next successor: four ways through it *)
Emitting == step = "search" /\ todo # <<>>
E == Head(todo)

SeenFirst == m.cutActs = {} /\ m.view = "none" /\ group = {}          \* :27044-27053

Emitted ==
    /\ found' = found \cup {E[3]}
    /\ taken' = taken \cup {ActOf(E)}
    /\ todo' = Tail(todo)
    /\ UNCHANGED <<m, group, flip, route, at, nsteps, lasso>>

ActionViolated == IF BadStep(E) THEN Stop("action") ELSE UNCHANGED <<verdict, step>>   \* :26914

NextEmitKnown ==       \* :27106-27114: looked up before the constraints
    /\ Emitting /\ SeenFirst /\ IsKept(Fp(E[3]))
    /\ edges' = WithEdge(edges, at, KeptAt(Fp(E[3])), E)
    /\ ActionViolated
    /\ UNCHANGED seen
    /\ Emitted

NextEmitOutside ==     \* :27118-27137: not kept, its invariants checked
    /\ Emitting /\ ~(SeenFirst /\ IsKept(Fp(E[3])))
    /\ ~InModel(E[3]) \/ ~StepIn(E)
    /\ IF BadState(E[3]) THEN Stop("invariant") ELSE ActionViolated
    /\ UNCHANGED <<seen, edges>>
    /\ Emitted

NextEmitFound ==       \* :27143-27147: its class is kept, so no invariant is checked
    /\ Emitting /\ ~SeenFirst
    /\ InModel(E[3]) /\ StepIn(E) /\ IsKept(Fp(E[3]))
    /\ edges' = WithEdge(edges, at, KeptAt(Fp(E[3])), E)
    /\ ActionViolated
    /\ UNCHANGED seen
    /\ Emitted

NextEmitNew ==         \* :27148-27169
    /\ Emitting
    /\ InModel(E[3]) /\ StepIn(E) /\ ~IsKept(Fp(E[3]))
    /\ seen' = Append(seen, [st |-> E[3], fp |-> Fp(E[3])])
    /\ edges' = WithEdge(Append(edges, <<>>), at, Len(seen) + 1, E)
    /\ IF BadState(E[3]) THEN Stop("invariant") ELSE ActionViolated
    /\ Emitted

SearchEnd ==
    /\ step = "search" /\ todo = <<>> /\ at = Len(seen)
    /\ step' = "live"
    /\ UNCHANGED <<m, group, flip, route, seen, edges, at, todo, found, taken, nsteps, verdict, lasso>>

(* -simulate: one behavior of at most sim states, any successor at a time,
   from any initial state. Its states are kept once each, as the liveness
   check of a behavior takes them. *)
SimStep ==
    /\ step = "sim" /\ seen # <<>>
    /\ IF at = 0
       THEN /\ \E i \in 1..Len(seen) : at' = i
            /\ nsteps' = 1
            /\ UNCHANGED <<seen, edges, found, taken, verdict, step>>
       ELSE LET next == Range(Steps(seen[at].st)) IN
            /\ nsteps < m.sim /\ next # {}
            /\ nsteps' = nsteps + 1
            /\ \E e \in next :
                 LET known == IsKept(Fp(e[3]))
                     to == IF known THEN KeptAt(Fp(e[3])) ELSE Len(seen) + 1 IN
                 /\ InModel(e[3]) /\ StepIn(e)
                 /\ seen' = IF known THEN seen ELSE Append(seen, [st |-> e[3], fp |-> Fp(e[3])])
                 /\ edges' = WithEdge(IF known THEN edges ELSE Append(edges, <<>>), at, to, e)
                 /\ at' = to
                 /\ found' = found \cup {e[3]}
                 /\ taken' = taken \cup {ActOf(e)}
                 /\ IF BadState(e[3]) THEN Stop("invariant")
                    ELSE IF BadStep(e) THEN Stop("action")
                    ELSE UNCHANGED <<verdict, step>>
    /\ UNCHANGED <<m, group, flip, route, todo, lasso>>

SimEnd ==
    /\ step = "sim"
    /\ at > 0
    /\ nsteps = m.sim \/ ~ENABLED SimStep
    /\ step' = "live"
    /\ UNCHANGED <<m, group, flip, route, seen, edges, at, todo, found, taken, nsteps, verdict, lasso>>

-----------------------------------------------------------------------------
(* The temporal check, on the graph kept: a lasso from an initial state that
   breaks []P or [][A]_v and is fair *)

Nodes == 1..Len(seen)
Edge(i, j) == \E k \in 1..Len(edges[i]) : edges[i][k][1] = j

RECURSIVE Close(_)
Close(r) ==
    LET more == r \cup {j \in Nodes : \E i \in r : Edge(i, j)} IN
    IF more = r THEN r ELSE Close(more)
From(i) == Close({i})

(* real_successors, :34187: whether some step of i changes it into a state
   kept as j *)
RealStep(i, j) == \E e \in Range(Steps(seen[i].st)) : Fp(e[3]) = seen[j].fp /\ e[3] # seen[i].st
RealBad(i, j)  == \E e \in Range(Steps(seen[i].st)) :
                     Fp(e[3]) = seen[j].fp /\ e[3] # seen[i].st /\ ActOf(e) \in m.badActs

(* A fair behavior goes on from i: it ends stuttering where WF_v(Next) lets
   it, or goes round a cycle that takes a step of Next. ENABLED <<Next>>_v is
   that of the specification, whatever the constraints cut. *)
FairFrom(i) ==
    \/ ~m.fair
    \/ \E j \in From(i) : \A e \in Range(Steps(seen[j].st)) : e[3] = seen[j].st
    \/ \E j \in From(i) : \E k \in Nodes : Edge(j, k) /\ RealStep(j, k) /\ j \in From(k)

FairLasso ==
    \/ route.box = "temporal" /\ \E i \in Nodes : seen[i].st \in m.bad /\ FairFrom(i)
    \/ route.act = "temporal" /\ \E i, j \in Nodes : Edge(i, j) /\ RealBad(i, j) /\ FairFrom(j)

LiveViolated ==        \* live_violated, :37127-37136, then report_success
    /\ step = "live"
    /\ IF FairLasso THEN verdict' = "temporal" ELSE verdict' = "ok"
    /\ step' = IF m.walk > 0 THEN "lasso" ELSE "end"
    /\ at' = 0
    /\ UNCHANGED <<m, group, flip, route, seen, edges, todo, found, taken, nsteps, lasso>>

-----------------------------------------------------------------------------
(* The counterexample printed for some temporal property: any walk of the
   graph that comes back. print_counterexample (:35243) copies each step's
   action from the kept edge (pnode_act, :34275); lasso_values (:35006)
   makes each state again from the one printed before it, by the first step
   to a state with the kept one's fingerprint (replay, :19545); -strict takes
   one that serves the property (lasso_step, :34957), any of them here. *)

Replayed(from, j) ==
    LET s == Steps(from)
        fits == {k \in 1..Len(s) : Fp(s[k][3]) = seen[j].fp} IN
    IF fits = {} THEN {}
    ELSE IF m.strict THEN {s[k][3] : k \in fits}
    ELSE {s[CHOOSE k \in fits : \A k2 \in fits : k <= k2][3]}

LastSt == lasso[Len(lasso)].to

LassoBegin ==          \* a state Init makes, as the search met it
    /\ step = "lasso" /\ lasso = <<>>
    /\ \E i \in 1..Len(m.inits) :
         /\ IsKept(Fp(m.inits[i]))
         /\ LET j == KeptAt(Fp(m.inits[i])) IN
            /\ lasso' = <<[from |-> seen[j].st, to |-> seen[j].st, act |-> <<0, "">>, node |-> j, back |-> FALSE]>>
            /\ at' = j
    /\ UNCHANGED <<m, step, group, flip, route, seen, edges, todo, found, taken, nsteps, verdict>>

(* print_lasso, :35205-35231. It walks the behavior graph's nodes, each a
   state and a node of the tableau (lasso_nodes): one state may be passed again,
   as a state of another node, before the step back closes the lasso. *)
LassoStep ==
    /\ step = "lasso" /\ lasso # <<>> /\ Len(lasso) <= m.walk
    /\ \E k \in 1..Len(edges[at]), back \in BOOLEAN :
         LET j == edges[at][k][1] IN
         /\ back => \E i \in 1..Len(lasso) : lasso[i].node = j
         /\ \E to \in Replayed(LastSt, j) :
            /\ lasso' = Append(lasso, [from |-> LastSt, to |-> to, act |-> edges[at][k][2],
                                       node |-> j, back |-> back])
            /\ at' = j
            /\ step' = IF back THEN "end" ELSE step
    /\ UNCHANGED <<m, group, flip, route, seen, edges, todo, found, taken, nsteps, verdict>>

SearchNext ==
    \/ PermutationGroup \/ UseParts
    \/ InitEmit \/ InitEnd
    \/ ExpandState \/ NextEmitKnown \/ NextEmitOutside \/ NextEmitFound \/ NextEmitNew \/ SearchEnd
    \/ SimStep \/ SimEnd
    \/ LiveViolated \/ LassoBegin \/ LassoStep

-----------------------------------------------------------------------------
(* What the user answers for. A permutation set is applied by TLC if its
   definition's body has fewer parts than it has functions (Tool.
   getSymmetryPerms); then the specification must be symmetric. A VIEW is
   the user's too. *)

TotalMap(p) == [x \in S |-> IF x \in DOMAIN p THEN p[x] ELSE x]
RECURSIVE TrueGen(_)
TrueGen(g) ==
    LET more == g \cup {[x \in S |-> p[q[x]]] : p \in {TotalMap(r) : r \in m.gens}, q \in g} IN
    IF more = g THEN g ELSE TrueGen(more)
TrueGroup == TrueGen({[x \in S |-> x]})

ByTrue(st, p) == [f |-> [y \in S |-> st.f[CHOOSE x \in S : p[x] = y]],
                  w |-> [i \in 1..m.slots |-> p[st.w[i]]]]

SymmetricModel ==
    \A p \in TrueGroup :
        /\ \A Q \in {Range(m.inits), m.bad, m.cut} : {ByTrue(st, p) : st \in Q} = Q
        /\ \A i \in 1..Len(m.moves) : {p[s] : s \in m.moves[i].who} = m.moves[i].who

TLCApplies == m.args < Cardinality(m.gens)
UserFault  == m.view # "none" \/ (TLCApplies /\ ~SymmetricModel)

(* The states reachable by the specification within the constraints. *)
RECURSIVE Reach(_)
Reach(r) ==
    LET ok(e) == InModel(e[3]) /\ StepIn(e)
        more == r \cup UNION {{e[3] : e \in {x \in Range(Steps(st)) : ok(x)}} : st \in r} IN
    IF more = r THEN r ELSE Reach(more)
Reachable == Reach({st \in Range(m.inits) : InModel(st)})

(* Scenario 3 *)
EveryClassRepresented ==
    (verdict = "ok" /\ m.sim = 0 /\ ~UserFault) =>
        /\ \A st \in Reachable : \E i \in Nodes : \E p \in TrueGroup : ByTrue(st, p) = seen[i].st
        /\ \A i \in Nodes : seen[i].st \in Reachable

(* A set TLC drops leaves the search as without one: D-25 as the code has it *)
DroppedSetHasNoEffect ==
    (step = "end" /\ m.gens # {} /\ ~TLCApplies) => group = {}

StepLabelTrue ==
    \A i \in 2..Len(lasso) :
        \E e \in Range(Steps(lasso[i].from)) :
            <<e[1], e[2]>> = lasso[i].act /\ e[3] = lasso[i].to

(* Scenario 4. WF_v(Next) keeps no finite behavior from going on fairly in
   the uncut specification, so a state or step that breaks P, once found,
   breaks the property. *)
ReachableViolationReported ==
    (verdict = "ok" /\ ~UserFault) =>
        /\ found \cap m.bad = {}
        /\ m.as = "property" => taken \cap m.badActs = {}

(* Structure *)
SearchTypeOK ==
    /\ step \in {"symmetry", "parts", "init", "search", "sim", "live", "lasso", "end"}
    /\ Len(edges) = Len(seen)
    /\ at \in 0..Len(seen)
    /\ verdict \in {"running", "invariant", "action", "deadlock", "temporal", "ok"}

KeptOnce == \A i, j \in Nodes : seen[i].fp = seen[j].fp => i = j
KeptIsFound == \A i \in Nodes : seen[i].st \in found
KeptInModel == \A i \in Nodes : InModel(seen[i].st)
EdgesAreSteps ==
    \A i \in Nodes : \A k \in 1..Len(edges[i]) :
        \E e \in Range(Steps(seen[i].st)) :
            <<e[1], e[2]>> = edges[i][k][2] /\ Fp(e[3]) = seen[edges[i][k][1]].fp
=============================================================================
