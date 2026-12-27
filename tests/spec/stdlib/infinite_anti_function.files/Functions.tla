---- MODULE Functions ----
\* The operator the test uses: TLC and Manyan replace it by their own.
LOCAL INSTANCE Naturals
LOCAL INSTANCE Sequences
AntiFunction(f) == CHOOSE g \in {<<>>} : TRUE
====
