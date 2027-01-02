---- MODULE PaxosShapes ----
\* Single-decree Paxos whose messages are records of five shapes.
\* Written for this benchmark; not taken from another source.
EXTENDS Integers, FiniteSets
CONSTANTS Acceptors, Values, MaxBallot

Ballots == 0..MaxBallot
Quorums == {Q \in SUBSET Acceptors : Cardinality(Q) * 2 > Cardinality(Acceptors)}

VARIABLES msgs, maxBal, maxVBal, maxVal
vars == <<msgs, maxBal, maxVBal, maxVal>>

Send(m) == msgs' = msgs \cup {m}

Init == /\ msgs = {}
        /\ maxBal = [a \in Acceptors |-> -1]
        /\ maxVBal = [a \in Acceptors |-> -1]
        /\ maxVal = [a \in Acceptors |-> "none"]

Phase1a(b) == /\ Send([type |-> "1a", bal |-> b])
              /\ UNCHANGED <<maxBal, maxVBal, maxVal>>

Phase1b(a) ==
  \E m \in msgs :
    /\ m.type = "1a" /\ m.bal > maxBal[a]
    /\ maxBal' = [maxBal EXCEPT ![a] = m.bal]
    /\ Send([type |-> "1b", acc |-> a, bal |-> m.bal, mbal |-> maxVBal[a], mval |-> maxVal[a]])
    /\ UNCHANGED <<maxVBal, maxVal>>

Phase2a(b, v) ==
  /\ ~ \E m \in msgs : m.type = "2a" /\ m.bal = b
  /\ \E Q \in Quorums :
       LET S == {m \in msgs : m.type = "1b" /\ m.bal = b /\ m.acc \in Q}
       IN /\ \A a \in Q : \E m \in S : m.acc = a
          /\ \/ \A m \in S : m.mbal = -1
             \/ \E m \in S : /\ m.mval = v /\ m.mbal >= 0
                             /\ \A n \in S : n.mbal <= m.mbal
  /\ Send([type |-> "2a", bal |-> b, val |-> v])
  /\ UNCHANGED <<maxBal, maxVBal, maxVal>>

Phase2b(a) ==
  \E m \in msgs :
    /\ m.type = "2a" /\ m.bal >= maxBal[a]
    /\ maxBal' = [maxBal EXCEPT ![a] = m.bal]
    /\ maxVBal' = [maxVBal EXCEPT ![a] = m.bal]
    /\ maxVal' = [maxVal EXCEPT ![a] = m.val]
    /\ Send([type |-> "2b", acc |-> a, bal |-> m.bal, val |-> m.val])

Learn(b, v) ==
  /\ \E Q \in Quorums : \A a \in Q :
       \E m \in msgs : m.type = "2b" /\ m.acc = a /\ m.bal = b /\ m.val = v
  /\ Send([type |-> "learned", bal |-> b, val |-> v])
  /\ UNCHANGED <<maxBal, maxVBal, maxVal>>

Next == \/ \E b \in Ballots : Phase1a(b)
        \/ \E a \in Acceptors : Phase1b(a) \/ Phase2b(a)
        \/ \E b \in Ballots, v \in Values : Phase2a(b, v) \/ Learn(b, v)

Spec == Init /\ [][Next]_vars

Agreement == \A m, n \in msgs : (m.type = "learned" /\ n.type = "learned") => m.val = n.val
TypeOK == \A m \in msgs : m.type \in {"1a", "1b", "2a", "2b", "learned"}
====
