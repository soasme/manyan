---- MODULE action_label_operator_argument_instance ----
\* TLC then fails writing its trace spec, the state's action naming an operator.
\* oracle options: -noGenerateSpecTE
\* So does one seen through an instance. (#863)
VARIABLE lamp
Boot == lamp = "off"
Dark == lamp = "off"
Same(word) == word
I == INSTANCE LabSub
Move == I!Drive(Same)
====
INIT Boot
NEXT Move
INVARIANT Dark
