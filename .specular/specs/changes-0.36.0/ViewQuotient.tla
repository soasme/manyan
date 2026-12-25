------------------------------ MODULE ViewQuotient ------------------------------
(***************************************************************************)
(* Pure operators for Scenario 2: the liveness check of a fair property    *)
(* under a VIEW.  Two verdicts are computed over one small instance:     *)
(*   RealViolation : a lasso of REAL steps satisfies the negated property  *)
(*                   and the fairness (what TLA+ means; the oracle)        *)
(*   CodeViolation : a lasso of the QUOTIENT graph (one representative per *)
(*                   view) with Manyan's step admission:                   *)
(*                   collect_view_always / view_step / pnode_steps /       *)
(*                   fair_step (manyan.c:37374-37398, 37703, 37791-37800)  *)
(*                                                                         *)
(* A formula is the NEGATION of the checked property, in negation normal   *)
(* form, as a tuple:                                                       *)
(*   <<"lit", atom, sign>>  <<"and", f, g>>  <<"or", f, g>>               *)
(*   <<"alw", f>>  <<"ev", f>>                                             *)
(* Manyan's TF_ATOM / TF_AND / TF_ALWAYS / TF_EVENTUALLY / TF_OR.          *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

Atoms == {"p", "q"}

Lit(a, sign) == <<"lit", a, sign>>

(*************************** curated negations *****************************)
(* The shapes of brief Q-2 and D-3.  Index in the comment is the FormSel    *)
(* index used by the cfgs.                                                  *)
Forms == <<
  << "alw", Lit("p", TRUE) >>,                                         \* 1  []p            (neg of <>~p)
  << "ev", << "and", Lit("p", TRUE), << "alw", Lit("q", FALSE) >> >> >>,   \* 2  <>(p /\ []~q)   (neg of p ~> q, D-3)
  << "ev", << "alw", Lit("q", FALSE) >> >>,                            \* 3  <>[]~q         (neg of []<>q)
  << "alw", << "ev", Lit("q", TRUE) >> >>,                             \* 4  []<>q          (neg of <>[]~q)
  << "and", << "alw", Lit("p", TRUE) >>, << "alw", << "ev", Lit("q", TRUE) >> >> >>, \* 5 []p /\ []<>q
  << "ev", << "and", Lit("p", TRUE), << "ev", Lit("q", TRUE) >> >> >>, \* 6  <>(p /\ <>q)    (P5 of D-3)
  << "alw", << "or", Lit("p", TRUE), Lit("q", TRUE) >> >>,             \* 7  [](p \/ q)     (OR under [])
  << "ev", Lit("p", TRUE) >>,                                          \* 8  <>p
  << "alw", << "and", Lit("p", TRUE), Lit("q", TRUE) >> >>,            \* 9  [](p /\ q)
  << "ev", << "alw", << "or", Lit("p", FALSE), Lit("q", FALSE) >> >> >>, \* 10 <>[](~p \/ ~q)
  << "and", << "ev", Lit("p", TRUE) >>, << "alw", Lit("q", FALSE) >> >>, \* 11 <>p /\ []~q
  << "alw", << "ev", << "and", Lit("p", TRUE), << "alw", Lit("q", FALSE) >> >> >> >>, \* 12 []<>(p /\ []~q)
  << "ev", << "alw", Lit("p", TRUE) >> >>,                             \* 13 <>[]p
  << "and", << "ev", << "alw", Lit("p", TRUE) >> >>, << "alw", << "ev", Lit("q", TRUE) >> >> >> \* 14 <>[]p /\ []<>q
>>

(************************* collect_view_always ****************************)
(* manyan.c:37374-37380: atoms reached from the top through AND and ALWAYS  *)
(* only; OR and EVENTUALLY are not entered.                                 *)
RECURSIVE CollectAlways(_, _)
CollectAlways(f, always) ==
    IF f[1] = "and" THEN CollectAlways(f[2], always) \cup CollectAlways(f[3], always)
    ELSE IF f[1] = "alw" THEN CollectAlways(f[2], TRUE)
    ELSE IF f[1] = "lit" /\ always THEN {f}
    ELSE {}

(************************ formula on a lasso ******************************)
(* Lasso: w is a sequence of nodes, the step after w[Len(w)] goes back to   *)
(* w[c].                                                                    *)
RECURSIVE EvalAt(_, _, _, _, _)
EvalAt(w, c, Lab, f, i) ==
    LET L == Len(w)
        Reach(j) == IF j < c THEN j..L ELSE c..L
    IN CASE f[1] = "lit" -> ((f[2] \in Lab[w[i]]) = f[3])
         [] f[1] = "and" -> EvalAt(w, c, Lab, f[2], i) /\ EvalAt(w, c, Lab, f[3], i)
         [] f[1] = "or"  -> EvalAt(w, c, Lab, f[2], i) \/ EvalAt(w, c, Lab, f[3], i)
         [] f[1] = "alw" -> \A j \in Reach(i) : EvalAt(w, c, Lab, f[2], j)
         [] f[1] = "ev"  -> \E j \in Reach(i) : EvalAt(w, c, Lab, f[2], j)

RECURSIVE Walks(_, _, _, _)
\* All walks of k nodes from Start along Steps.
Walks(Start, Nodes, Steps, k) ==
    IF k = 1 THEN {<<s>> : s \in Start}
    ELSE UNION {{Append(w, t) : t \in {u \in Nodes : <<w[k - 1], u>> \in Steps}} :
                w \in Walks(Start, Nodes, Steps, k - 1)}

\* Does some lasso of at most Lmax nodes from Start satisfy phi and the weak
\* fairness of the Next action?  Stuttering steps are in Steps; Took is the
\* set of steps that count as a step of Next; Enabled the nodes where Next is
\* enabled.
LassoViolation(Start, Nodes, Steps, Took, Enabled, Lab, fair, phi, Lmax) ==
    \E k \in 1..Lmax :
      \E w \in Walks(Start, Nodes, Steps, k) :
        \E c \in 1..k :
          /\ <<w[k], w[c]>> \in Steps
          /\ EvalAt(w, c, Lab, phi, 1)
          /\ ~ (/\ fair
                /\ \A i \in c..k : w[i] \in Enabled
                /\ \A i \in c..k : <<w[i], w[IF i < k THEN i + 1 ELSE c]>> \notin Took)

(**************************** the instance *********************************)
\* G = [S, E, L, V, I, F, rep]; E has no self loops (a real step changes
\* the state), V maps S to {0, 1}, F says WF_vars(Next).
Succ(G, s) == {t \in G.S : <<s, t>> \in G.E}

RECURSIVE Iterate(_, _, _)
Iterate(G, X, k) ==
    IF k = 0 THEN X
    ELSE Iterate(G, X \cup {t \in G.S : \E s \in X : <<s, t>> \in G.E}, k - 1)

RealReach(G) == Iterate(G, G.I, Cardinality(G.S))

QStart(G) == {G.rep[G.V[i]] : i \in G.I}

\* The views the search reaches: those of the initial states, and those of the
\* successors of the representative of a view reached.
RECURSIVE VReach(_, _, _)
VReach(G, X, k) ==
    IF k = 0 THEN X
    ELSE VReach(G, X \cup {G.V[t] : t \in UNION {Succ(G, G.rep[v]) : v \in X}}, k - 1)
RViews(G) == VReach(G, {G.V[i] : i \in G.I}, Cardinality(G.S))

\* The nodes of TLC's graph: the representative of each view reached.
QNodes(G) == {G.rep[v] : v \in RViews(G)}

\* The representative is the first state found of its view: an initial state
\* if its view has one, else a successor of a representative.  Views the
\* search never reaches get state 0 (one value, not many).
ValidRep(G) ==
    /\ \A v \in (0..1) \ RViews(G) : G.rep[v] = 0
    /\ \A v \in RViews(G) :
         /\ G.V[G.rep[v]] = v
         /\ IF \E i \in G.I : G.V[i] = v
            THEN G.rep[v] \in G.I
            ELSE \E r \in QNodes(G) : G.rep[v] \in Succ(G, r)

StutterPairs(Nodes) == {<<s, s>> : s \in Nodes}

\* Real behaviours.
RealViolation(G, phi, Lmax) ==
    LassoViolation(G.I, G.S, G.E \cup StutterPairs(G.S), G.E,
                   {s \in G.S : Succ(G, s) /= {}}, G.L, G.F, phi, Lmax)

\* The quotient graph under a VIEW: one node per view, an edge from a node to
\* the node of each real successor.  (TLC's own check of this graph decides an
\* edge by the tableau's consistency with the real successor; it is not
\* modelled here: on the brief's D-3 and on a dead-end variant it answers as
\* the real run of TLC a121004 does only in part, so no TLC verdict is used.)
QuotientEdges(G) == UNION {{<<r, G.rep[G.V[t]]>> : t \in Succ(G, r)} : r \in QNodes(G)}

\* Manyan's admission of a step under a VIEW.  view_step (37384-37398): some
\* real step of r to a state of m's view whose atoms of `always` hold.
ViewOK(G, always, r, m) ==
    \E t \in Succ(G, r) :
        /\ G.rep[G.V[t]] = m
        /\ \A f \in always : (f[2] \in G.L[t]) = f[3]

CodeViolation(G, phi, Lmax) ==
    LET qn == QNodes(G)
        always == CollectAlways(phi, FALSE)                      \* live_setup, 39093
        okpairs == {<<r, m>> \in qn \X qn : ViewOK(G, always, r, m)}
        \* pnode_steps (37703): a step to ANOTHER node needs view_step; a step
        \* to the node itself (target == s) and stuttering do not.
        steps == {<<r, m>> \in QuotientEdges(G) : r = m \/ <<r, m>> \in okpairs}
                  \cup StutterPairs(qn)
    IN LassoViolation(QStart(G), qn, steps,
                      okpairs,                                    \* fair_step (37791-37800)
                      {s \in qn : Succ(G, s) /= {}}, G.L, G.F, phi, Lmax)

(**************************** the instance set *****************************)
\* All instances of NS states (a prefix 0..NS-1), formulas of FormSel.
Instances(NS, FormSel) ==
    LET S == 0..(NS - 1)
        Pairs == {<<a, b>> \in S \X S : a /= b}
    IN {[S |-> S, E |-> E, L |-> L, V |-> V, I |-> I, F |-> F, phi |-> Forms[k],
         rep |-> rep] :
          E \in SUBSET Pairs,
          L \in [S -> SUBSET Atoms],
          V \in [S -> 0..1],
          I \in (SUBSET S) \ {{}},
          F \in BOOLEAN,
          k \in FormSel,
          rep \in [0..1 -> S]}

=============================================================================
