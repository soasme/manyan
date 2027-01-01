---- MODULE ExceptPart ----
\* [f EXCEPT ![k] = e] of a tuple, a record or a function written out whose components are sets ref keeps
\* unevaluated ({n} \X {2}, [{1} -> {n}], [b : {n}]), then read: e a set that does not name `@` (Tuple, Record,
\* FcnSet, RecSet, Fcn, Kept, Other). AtOld's e is `@`, the old set kept unevaluated, which stands for itself;
\* Filter's e is a filter of a set written out by a plain test, which `plain` reads.
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Tuple == [<<{n} \X {2}>> EXCEPT ![1] = {}][1] = {}
Record == [[a |-> {n} \X {2}] EXCEPT !.a = {}].a = {}
FcnSet == [[a |-> [{1} -> {n}]] EXCEPT !.a = {}].a = {}
RecSet == [[a |-> [b : {n}]] EXCEPT !.a = {}].a = {}
Fcn == [[x \in {1, 2} |-> SUBSET {x}] EXCEPT ![1] = {}][2] = {{}, {2}}
Kept == [<<{n} \X {2}, {3}>> EXCEPT ![2] = {n}][1] = {<<n, 2>>}
Other == [<<{n} \X {2}>> EXCEPT ![1] = {n} \cup {2}][1] = {n, 2}
AtOld == [<<{n} \X {2}>> EXCEPT ![1] = @][1] = {<<n, 2>>}
Filter == [<<{n} \X {2}>> EXCEPT ![1] = {x \in {1, 2} : x > 1}][1] = {2}
====
