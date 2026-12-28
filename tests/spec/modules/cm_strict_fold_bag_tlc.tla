---- MODULE cm_strict_fold_bag_tlc ----
\* TLC's override, kept without -strict (#1270).
EXTENDS Integers, BagsExt, TLC
ASSUME PrintT(FoldBag(LAMBDA a, b : 10 * a + b, 7, 2 :> 3))
====
