---- MODULE voteproof_lncheck_final ----
\* TLC's test model VoteProof/MC.cfg has a deadlock and violates its liveness
\* property. With -lncheck final the deadlock is reported, by TLC and Manyan;
\* by default either may report the property first (#1732).
\* options: -lncheck final
EXTENDS VoteProof, TLC
CONSTANTS a1, a2, a3
MCAcceptor == {a1, a2, a3}
MCQuorum == {{a1, a2}, {a1, a3}, {a2, a3}}
MCValue == {"v1", "v2"}
MCNat == 0..4
MCProp == (TRUE ~> FALSE)
====
CONSTANTS
a1 = a1
a2 = a2
a3 = a3
Acceptor <- MCAcceptor
Quorum <- MCQuorum
Value <- MCValue
Nat <- MCNat
SPECIFICATION
Spec
PROPERTY
MCProp
