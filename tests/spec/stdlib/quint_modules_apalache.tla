---- MODULE quint_modules_apalache ----
\* Apalache is built in, as Quint's TLA+ extends it: each operator gives a
\* value, and a near miss does not. Skolem, Expand and ConstCardinality are
\* hints, and the identity; Guess is an element; Gen is the empty set.
EXTENDS Integers, Sequences, FiniteSets, TLC, Apalache
VARIABLE x
Add(a, b) == a + b
Step(a, i) == a * 2 + i
Check(name, ok) == Assert(ok, name)
Init == /\ x = 0
        /\ Check("Skolem", Skolem({1, 2}) = {1, 2} /\ Skolem(3) # 4)
        /\ Check("Expand", Expand(1..3) = {1, 2, 3} /\ Expand(1..3) # {1, 2})
        /\ Check("ConstCardinality", ConstCardinality(Cardinality({1, 2})) = 2 /\ ConstCardinality(3) # 2)
        /\ Check("Guess", Guess({7}) = 7 /\ Guess({1, 2}) \in {1, 2} /\ Guess({1, 2}) # 3)
        /\ Check("Gen", Gen(3) = {} /\ Gen(3) # {1})
        /\ Check("MkSeq", MkSeq(3, LAMBDA i : i * i) = <<1, 4, 9>> /\ MkSeq(3, LAMBDA i : i * i) # <<0, 1, 4>> /\ MkSeq(0, LAMBDA i : i) = <<>>)
        /\ Check("FunAsSeq", FunAsSeq([i \in 1..3 |-> i + 1], 2, 3) = <<2, 3>> /\ FunAsSeq([i \in 1..3 |-> i + 1], 2, 3) # <<2, 3, 4>>)
        /\ Check("SetAsFun", SetAsFun({<<1, "a">>, <<2, "b">>}) = (1 :> "a" @@ 2 :> "b") /\ SetAsFun({<<1, "a">>, <<2, "b">>}) # (1 :> "b" @@ 2 :> "a"))
        /\ Check("Repeat", Repeat(Step, 3, 1) = 19 /\ Repeat(Step, 2, 1) # 19 /\ Repeat(Step, 0, 5) = 5)
        /\ Check("ApaFoldSet", ApaFoldSet(Add, 0, {1, 2, 3}) = 6 /\ ApaFoldSet(Add, 1, {1, 2, 3}) # 6 /\ ApaFoldSet(Add, 9, {}) = 9)
        /\ Check("ApaFoldSeqLeft", ApaFoldSeqLeft(Step, 0, <<1, 0, 1>>) = 5 /\ ApaFoldSeqLeft(Step, 0, <<1, 1, 0>>) # 5)
Next == x' := x + 1
Inv == x < 3
====
INIT Init
NEXT Next
INVARIANT Inv
