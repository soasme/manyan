\* options: -length 4
\* IsPrefix, which Manyan computes natively, applied to a sequence not yet
\* known: symbolic checking takes its TLA+ definition. (tlaplus/Examples'
\* tcp/APtcp, refused since IsPrefix became native.)
---- MODULE native_by_definition ----
EXTENDS Integers, Sequences, SequencesExt
VARIABLE
  \* @type: Seq(Int);
  log
Init == log = <<>>
Next == Len(log) < 3 /\ \E v \in {1, 2} : log' = Append(log, v)
\* @type: Bool;
Inv == Len(log) > 0 => IsPrefix(<<log[1]>>, log)
\* @type: Bool;
Wrong == ~IsPrefix(<<1, 2>>, log)
====
INIT Init
NEXT Next
INVARIANT Inv
INVARIANT Wrong
