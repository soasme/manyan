---- MODULE step_instance_clash ----
\* An INSTANCE step of a module nested in the file reads it as a file too, so
\* the two clash, as SANY.
EXTENDS Naturals
---- MODULE Helper ----
Unit == 1
    ====
LEMMA 1 = 1
<1>a. SUFFICES 1 = 1
  OBVIOUS
<1>b. INSTANCE Helper
<1>q. QED
====
