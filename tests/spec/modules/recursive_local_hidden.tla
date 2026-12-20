---- MODULE recursive_local_hidden ----
\* options: -strict
\* semantics: LOCAL hides a definition of an operator declared RECURSIVE, which SANY exports
\* An extending module may define its own Sum: M's is LOCAL.
EXTENDS Naturals, M, TLC
Sum(n) == 100
ASSUME PrintT(<<Total, Sum(3)>>)
====
