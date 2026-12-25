---- MODULE tlcget_config_install_fingerprint ----
\* TLCGet("config") of a search has the fingerprint polynomial and the install.
\* options: -fp 5
EXTENDS TLC
VARIABLE idle
ASSUME PrintT("install" \in DOMAIN TLCGet("config"))
ASSUME PrintT(TLCGet("config").install # "unknown")
ASSUME PrintT(TLCGet("config").fingerprint)
Start == idle = TRUE
Step == UNCHANGED idle
====
INIT Start
NEXT Step
