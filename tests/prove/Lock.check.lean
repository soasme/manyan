-- what every generated file asks of `unfold_defs` fails for a tactic that no
-- `macro_rules` defines, as one that failed to would leave it
syntax (name := dropped) "dropped" : tactic
/-- error: the syntax `dropped` has no macro: no step would be tried -/
#guard_msgs in
#require_macro dropped
