---- MODULE random_element_non_set_domain ----
\* RandomElement of functions from what is no set: TLC's message (#1160).
EXTENDS Integers, TLC
ASSUME PrintT(RandomElement([2 -> {1}]))
====
