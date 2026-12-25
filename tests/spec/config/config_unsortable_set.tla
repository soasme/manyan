---- MODULE config_unsortable_set ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT Menu
ASSUME PrintT(Menu)
====
CONSTANT Menu = {12, "soup"}
