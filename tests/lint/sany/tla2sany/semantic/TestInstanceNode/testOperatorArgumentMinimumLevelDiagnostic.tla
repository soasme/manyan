\* SANY: test/tla2sany/semantic/TestInstanceNode.java, testOperatorArgumentMinimumLevelDiagnostic
---- MODULE testOperatorArgumentMinimumLevelDiagnostic ----
---- MODULE Inner ----
CONSTANT F(_, _)
op == F([]TRUE, 0)
====
INSTANCE Inner WITH F <- =
====
