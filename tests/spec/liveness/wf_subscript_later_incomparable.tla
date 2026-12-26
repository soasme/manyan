---- MODULE wf_subscript_later_incomparable ----
\* <<Jam>>_both changes gear, so TLC, which compares the two values of both
\* up to their first difference, never compares item with "none". (#858)
EXTENDS Naturals
VARIABLES gear, item
both == <<gear, item>>
Boot == gear = "low" /\ item = 10
Up == gear = "low" /\ gear' = "mid" /\ item' = 20
Jam == gear = "mid" /\ gear' = "top" /\ item' = "none"
Drop == gear = "top" /\ gear' = "low" /\ item' = 10
Run == Boot /\ [][Up \/ Jam \/ Drop]_both /\ WF_both(Jam)
Ends == <>(gear = "off")
====
SPECIFICATION Run
PROPERTY Ends
