---- MODULE PruneStd ----
EXTENDS PruneStdLib, PruneStdThms

\* PruneStdThms loses its LOCAL INSTANCE; PruneStdLib keeps its own, of a
\* built-in module, without which Nat is unknown.
THEOREM Safe == Yes /\ Numbers = Numbers
  BY DEF Yes, Numbers
====
