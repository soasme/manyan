---- MODULE FiniteSetsExt ----
\* CommunityModules' definition, which TLC evaluates.
LOCAL INSTANCE Naturals
LOCAL INSTANCE Folds
MapThenSumSet(op(_), set) == MapThenFoldSet(LAMBDA a, b : a + b, 0, op, LAMBDA s : CHOOSE x \in s : TRUE, set)
====
