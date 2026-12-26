---- MODULE finite_seq_of_seq ----
\* TLC asks whether S of Seq(S) is empty, without enumerating it: Seq({}) is
\* finite and not empty (#836).
EXTENDS FiniteSets, Sequences, TLC
ASSUME PrintT(<<IsFiniteSet(Seq({})), IsFiniteSet(Seq(Seq({}))), IsFiniteSet(Seq(SUBSET {}))>>)
====
