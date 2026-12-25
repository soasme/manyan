---- MODULE strict_big_constant_tlc ----
\* strict_big_constant without -strict: TLC's exit status, the crash's text not.
\* semantics: TLC ends in Java's NumberFormatException, a crash.
EXTENDS Integers, TLC
CONSTANT K
ASSUME PrintT(K = 2^70)
ASSUME PrintT({K, -K})
====
CONSTANT K = 1180591620717411303424
