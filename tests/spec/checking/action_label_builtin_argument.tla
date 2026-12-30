---- MODULE action_label_builtin_argument ----
\* semantics: TLC then crashes writing the operator to its trace spec (_TLCTrace), which is not copied
EXTENDS Sequences
VARIABLE lamp
Drive(Op(_,_)) == lamp = <<>> /\ lamp' = Op(<<1>>, <<2>>)
Boot == lamp = <<>>
Move == Drive(\o)
Dark == lamp = <<>>
====
INIT Boot
NEXT Move
INVARIANT Dark
