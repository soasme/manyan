---- MODULE tlcget_config_install ----
\* TLCGet("config") of a simulation has the install, and no fingerprint polynomial.
\* options: -simulate num=1 -depth 2
EXTENDS TLC
VARIABLE idle
ASSUME PrintT(<<"install" \in DOMAIN TLCGet("config"), "fingerprint" \in DOMAIN TLCGet("config")>>)
Start == idle = TRUE
Step == UNCHANGED idle
====
INIT Start
NEXT Step
