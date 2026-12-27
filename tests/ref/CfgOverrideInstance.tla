---- MODULE CfgOverrideInstance ----
\* A configuration value of a name an INSTANCE adds, one of a module with
\* parameters or a LOCAL one, changes the root's references to it, not the
\* instanced module's own. As TLC a121004 (tests/spec config/cfg_override_instance,
\* fix-822): no error, Kept holds, <<Lim, Twice, K, TwiceK>> is <<7, 6, 8, 6>>.
EXTENDS Naturals
VARIABLE seen
INSTANCE CfgOverrideParam WITH Base <- 5
LOCAL INSTANCE CfgOverrideLocal
Init == seen = <<Lim, Twice, K, TwiceK>>
Next == UNCHANGED seen
Kept == seen = <<7, 6, 8, 6>>
====
