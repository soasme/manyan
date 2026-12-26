---- MODULE action_label_operator_argument ----
\* TLC then fails writing its trace spec, the state's action naming an operator.
\* oracle options: -noGenerateSpecTE
\* An action's label shows an operator argument, as TLC. (#863)
VARIABLE lamp
Boot == lamp = "off"
Dark == lamp = "off"
Same(word) == word
Drive(Pick(_), k) == lamp = "off" /\ lamp' = Pick(k)
Move == \E z \in {"on"} : Drive(Same, z)
====
INIT Boot
NEXT Move
INVARIANT Dark
