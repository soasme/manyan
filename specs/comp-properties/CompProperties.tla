---- MODULE CompProperties ----
(***************************************************************************)
(* -comp with temporal PROPERTIES (#1928, the track of #1645). The check   *)
(* stores each state packed: a word that is the state's rank in its        *)
(* variable's layout. A state whose value falls outside the layout is one  *)
(* the engine takes: it is kept as it is, with a tag. The liveness check   *)
(* builds its behaviour graph from the stored states, unpacking each one   *)
(* where it expands it: the nodes in the order they are first found, an    *)
(* edge for each step with the action that took it, and an edge that stays *)
(* for stuttering. It then looks for a cycle that no fairness forbids and  *)
(* that never reaches the goal, and prints a lasso: a path to the cycle,   *)
(* and the cycle.                                                           *)
(*                                                                          *)
(* The spec runs the default search and the packed one side by side, one   *)
(* node at a time, and asks that the packed one's graph, unpacked, be the   *)
(* default's at every step, and that what each prints, the verdict, the     *)
(* lasso, and the states generated and distinct, be the same at the end.   *)
(*                                                                          *)
(* What the code does, from manyan comp's notes: a state's fingerprint is  *)
(* the engine's, of the values its ranks stand for, so a packed state and  *)
(* its unpacked copy are one node; keying a node on its words is the       *)
(* hunt Alias. A packed expansion that cannot decide (ly_fail) is redone by *)
(* the engine, and what it made before is dropped (the hunt KeepPartial).   *)
(* The model has one variable, so the mix of packed and engine records in  *)
(* one state is its Out.                                                     *)
(*                                                                          *)
(* A state is a number, its rank the same number; the layout holds states  *)
(* 1..6 except Out. The property is []<>Goal, with weak fairness of action  *)
(* 1 (the configs' Fair), under Which's graph.                              *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS Which,       \* the graph, 1 to 3
          Out,         \* states whose value is outside the layout
          Alias,       \* an out-of-layout state is kept as the word it wraps to (a rank)
          SortByKey,   \* the packed search takes the successors of an action in the order of their words
          MergeActs,   \* the packed graph keeps no action on an edge
          DropStutter, \* the packed graph has no edge for stuttering
          InferAt,     \* the states found while the first InferAt nodes expand are stored by the engine, later ones packed
          SplitForm,   \* a node is told by how it is stored, so a state stored one way and found again the other is two
          Fails,       \* states whose packed expansion gives up part way: the engine redoes them
          KeepPartial  \* the successors the packed expansion made before it gave up are kept

States == 1..6
NA == 2
Fair == {1}
G1 == <<(1 :> <<3, 2>> @@ 2 :> <<5, 4>> @@ 3 :> <<6>> @@ 4 :> <<2>> @@ 5 :> <<2>>), (1 :> <<6>>)>>
G2 == <<(1 :> <<2>> @@ 2 :> <<4>> @@ 3 :> <<6>> @@ 4 :> <<6>>), (2 :> <<3>> @@ 3 :> <<2>>)>>
G3 == <<(1 :> <<2>> @@ 2 :> <<3>>), <<>> >>
Succ(a, s) == LET m == <<G1, G2, G3>>[Which][a] IN IF a = 2 /\ Which = 3 THEN <<>> ELSE IF s \in DOMAIN m THEN m[s] ELSE <<>>
Goal == IF Which = 3 THEN {2} ELSE {6}

\* What a packed search stores for a state: its rank, or the state tagged (100 + s) when out of the layout.
Wrap(s) == ((s - 1) % 3) + 1
Key(s) == IF s \in Out THEN (IF Alias THEN Wrap(s) ELSE 100 + s) ELSE s
Unp(k) == IF k >= 100 THEN k - 100 ELSE k
KeyE(e, s) == IF e = "d" THEN s ELSE Key(s)
UnpE(e, k) == IF e = "d" THEN k ELSE Unp(k)

RECURSIVE Ins(_, _, _)
Ins(x, q, e) == IF q = <<>> THEN <<x>>
                ELSE IF KeyE(e, x[2]) < KeyE(e, Head(q)[2]) THEN <<x>> \o q ELSE <<Head(q)>> \o Ins(x, Tail(q), e)
RECURSIVE Sort(_, _)
Sort(q, e) == IF q = <<>> THEN <<>> ELSE Ins(Head(q), Sort(Tail(q), e), e)
RECURSIVE ActPairs(_, _, _)
ActPairs(a, u, q) == IF q = <<>> THEN <<>> ELSE <<<<a, Head(q)>>>> \o ActPairs(a, u, Tail(q))
RECURSIVE AllPairs(_, _)
AllPairs(a, u) == IF a > NA THEN <<>> ELSE ActPairs(a, u, Succ(a, u)) \o AllPairs(a + 1, u)
RECURSIVE ByAct(_, _, _)
ByAct(a, u, e) == IF a > NA THEN <<>> ELSE Sort(ActPairs(a, u, Succ(a, u)), e) \o ByAct(a + 1, u, e)
Pairs(e, u) == IF e = "p" /\ SortByKey THEN ByAct(1, u, e) ELSE AllPairs(1, u)

VARIABLES gD, gP     \* each search's graph: [nodes: words, edges: <<from, action, to>>, gen, qi]
vars == <<gD, gP>>

\* The node of a state: told by its value, as the engine's fingerprint does, or (SplitForm) by how it is stored.
Match(e, a, b) == IF e = "p" /\ SplitForm THEN a = b ELSE UnpE(e, a) = UnpE(e, b)
IndexOf(e, ns, k) == CHOOSE i \in 1..Len(ns) : Match(e, ns[i], k)
Has(e, ns, k) == \E i \in 1..Len(ns) : Match(e, ns[i], k)

AddEdge(e, g, p) ==
  LET k == IF e = "p" /\ g.qi <= InferAt /\ p[2] \notin Out THEN 100 + p[2] ELSE KeyE(e, p[2])
      new == ~Has(e, g.nodes, k)
      ns == IF new THEN Append(g.nodes, k) ELSE g.nodes
      lab == IF e = "p" /\ MergeActs THEN 1 ELSE p[1]
  IN [g EXCEPT !.nodes = ns, !.edges = Append(@, <<g.qi, lab, IndexOf(e, ns, k)>>), !.gen = @ + 1]
RECURSIVE AddAll(_, _, _)
AddAll(e, g, q) == IF q = <<>> THEN g ELSE AddAll(e, AddEdge(e, g, Head(q)), Tail(q))
Expand(e, g) ==
  LET u == UnpE(e, g.nodes[g.qi])
      ps == Pairs(e, u)
      qs == IF e = "p" /\ u \in Fails /\ KeepPartial /\ ps # <<>> THEN <<Head(ps)>> \o ps ELSE ps
      h == AddAll(e, g, qs)
      st == IF e = "p" /\ DropStutter THEN h ELSE [h EXCEPT !.edges = Append(@, <<g.qi, 0, g.qi>>)]
  IN [st EXCEPT !.qi = @ + 1]
Done(g) == g.qi > Len(g.nodes)

Start(e) == [nodes |-> <<KeyE(e, 1)>>, edges |-> <<>>, gen |-> 1, qi |-> 1]
Init == gD = Start("d") /\ gP = Start("p")
Next == \/ /\ ~(Done(gD) /\ Done(gP))
           /\ gD' = IF Done(gD) THEN gD ELSE Expand("d", gD)
           /\ gP' = IF Done(gP) THEN gP ELSE Expand("p", gP)
        \/ Done(gD) /\ Done(gP) /\ UNCHANGED vars   \* both searches are over
Spec == Init /\ [][Next]_vars

(*** What a graph prints. B is a graph with its nodes as states. ***)
Boxed(e, g) == [nodes |-> [i \in 1..Len(g.nodes) |-> UnpE(e, g.nodes[i])], edges |-> g.edges, gen |-> g.gen]
RECURSIVE Close(_, _)
Close(S, E) == LET T == S \cup {x[3] : x \in {y \in E : y[1] \in S}} IN IF T = S THEN S ELSE Close(T, E)
RECURSIVE MinOf(_)
MinOf(S) == CHOOSE x \in S : \A y \in S : x <= y
Report(B) ==
  LET N == 1..Len(B.nodes)
      E == {B.edges[i] : i \in 1..Len(B.edges)}
      Scc(i) == {j \in N : j \in Close({i}, E) /\ i \in Close({j}, E)}
      Inside(S) == {x \in E : x[1] \in S /\ x[3] \in S}
      Violating(S) == /\ Inside(S) # {}
                      /\ \A i \in S : B.nodes[i] \notin Goal
                      /\ \A a \in Fair : (\E x \in Inside(S) : x[2] = a) \/ (\E i \in S : ~\E x \in E : x[1] = i /\ x[2] = a)
      Bad == {Scc(i) : i \in {j \in N : Violating(Scc(j))}}
      S0 == CHOOSE S \in Bad : \A T \in Bad : MinOf(S) <= MinOf(T)
      c == MinOf(S0)
      Par(j) == B.edges[CHOOSE x \in 1..Len(B.edges) : B.edges[x][3] = j /\ \A y \in 1..(x - 1) : B.edges[y][3] # j][1]
      RECURSIVE Up(_)
      Up(j) == IF j = 1 THEN <<1>> ELSE Append(Up(Par(j)), j)
      \* the steps of the cycle: real ones, unless the SCC has only stuttering
      CE == IF \E x \in Inside(S0) : x[2] # 0 THEN {x \in Inside(S0) : x[2] # 0} ELSE Inside(S0)
      \* closed walks from c inside S0, as node sequences ending before c; the shortest, the least
      Walks(l) == {w \in [1..l -> S0] : w[1] = c /\ (\A i \in 1..(l - 1) : \E x \in CE : x[1] = w[i] /\ x[3] = w[i + 1])
                                       /\ (\E x \in CE : x[1] = w[l] /\ x[3] = c)}
      L == CHOOSE l \in 1..Cardinality(S0) : Walks(l) # {} /\ \A m \in 1..(l - 1) : Walks(m) = {}
      RECURSIVE Less(_, _, _)
      Less(a, b, i) == IF i > Len(a) THEN TRUE ELSE IF a[i] # b[i] THEN a[i] < b[i] ELSE Less(a, b, i + 1)
      cyc == CHOOSE w \in Walks(L) : \A v \in Walks(L) : Less(w, v, 1)
      St(q) == [i \in 1..Len(q) |-> B.nodes[q[i]]]
  IN IF Bad = {} THEN [verdict |-> "ok", gen |-> B.gen, distinct |-> Len(B.nodes)]
     ELSE [verdict |-> "violated", prefix |-> St(Up(c)), cycle |-> St(cyc), gen |-> B.gen, distinct |-> Len(B.nodes)]

TypeOK == /\ gD.qi \in Nat /\ gP.qi \in Nat /\ Len(gD.nodes) <= 6 /\ Len(gP.nodes) <= 6
\* The packed graph, unpacked, is the default's, at each step the two have reached together.
Agree == gD.qi = gP.qi => Boxed("p", gP) = Boxed("d", gD)
\* What the check prints, the verdict, the lasso and the counts, is the same.
Same == (Done(gD) /\ Done(gP)) => Report(Boxed("p", gP)) = Report(Boxed("d", gD))
====
