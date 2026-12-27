\* options: -strict -simulate num=20 -depth 30 -seed 1
\* semantics: TLC's graph of a behavior merges the states a VIEW makes one, and
\* so reports InSync violated on a behavior that keeps it.
---- MODULE simulate_view_replicated ----
\* With -strict a VIEW merges no states of a simulated behavior (#1207).
\* tlaplus/Examples' DistributedReplicatedLog, its logs their lengths.
EXTENDS Naturals
CONSTANTS Lag, Servers
VARIABLE log
Behind(i) == CHOOSE d \in 0..Lag : (\A j \in Servers : log[j] - log[i] <= d) /\ (d = 0 \/ \E j \in Servers : log[j] - log[i] = d)
Init == log = [s \in Servers |-> 0]
Copy(i) == \E j \in Servers : /\ log[j] > log[i]
                              /\ \E l \in {log[j] - log[i] - 1, log[j] - log[i]} : log' = [log EXCEPT ![i] = @ + l]
Extend(i) == /\ \A j \in Servers : log[j] <= log[i]
             /\ \E n \in 0..(Lag - CHOOSE d \in 0..Lag : (\A j \in Servers : log[i] - log[j] <= d) /\ \E j \in Servers : log[i] - log[j] = d) :
                    log' = [log EXCEPT ![i] = @ + n]
Next == \E i \in Servers : Copy(i) \/ Extend(i)
Spec == Init /\ [][Next]_log /\ \A s \in Servers : WF_log(Extend(s)) /\ WF_log(Copy(s))
Prefix == CHOOSE m \in {log[s] : s \in Servers} : \A s \in Servers : m <= log[s]
Suffixes == [s \in Servers |-> log[s] - Prefix]
InSync == \A i, j \in Servers : []<>(log[i] = log[j])
====
CONSTANTS
Servers = {n1, n2, n3}
Lag = 3
SPECIFICATION Spec
VIEW Suffixes
PROPERTY InSync
