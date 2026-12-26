---- MODULE random_subset_of_empty ----
\* A set one empty part makes empty has nothing to draw, whatever its other
\* parts are, which may not be enumerable. (soasme/manyan#412)
EXTENDS Integers, TLC, Randomization
ASSUME PrintT(RandomSubset(3, [Int -> {}]))
ASSUME PrintT(RandomSubset(2, [left : {}, right : Int]))
ASSUME PrintT(RandomSubset(5, Int \X (7..3)))
ASSUME PrintT(RandomSubset(1, [Int -> [Int -> {}]]))
ASSUME PrintT(RandomSubset(1, (1..50000) \X (1..50000) \X {}))
====
