
#### Row 4: unbounded \A \E

| # | input | position | model answer | proof line | covered? |
|---|---|---|---|---|---|
| 2 | `\E x : x = 1` | invariant | holds | proved as written | yes |
| 2 | `\E x : x = 1` | ASSUME | assumptions hold | proved | yes |
| 2 | `\E x : x = 1` | action | deadlock 3 | proved as written | yes |
| 2 | `\E x : x = 1` | value | TRUE | proved | yes |
| 3 | `\E x : x \in {1, 2} /\ x > 1` | invariant | holds | proved as written | yes |
| 3 | `\E x : x \in {1, 2} /\ x > 1` | ASSUME | assumptions hold | proved | yes |
| 3 | `\E x : x \in {1, 2} /\ x > 1` | action | deadlock 3 | proved as written | yes |
| 3 | `\E x : x \in {1, 2} /\ x > 1` | value | TRUE | proved | yes |
| 4 | `\A x : x \in {1, 2} => x > 0` | invariant | holds | proved as written | yes |
| 4 | `\A x : x \in {1, 2} => x > 0` | ASSUME | assumptions hold | proved | yes |
| 4 | `\A x : x \in {1, 2} => x > 0` | action | deadlock 3 | proved as written | yes |
| 4 | `\A x : x \in {1, 2} => x > 0` | value | TRUE | proved | yes |
| 5 | `\A x : x \in {1, 2} => x > 1` | invariant | invariant I 1 | proved as written | yes |
| 5 | `\A x : x \in {1, 2} => x > 1` | ASSUME | assume FALSE | proved | yes |
| 5 | `\A x : x \in {1, 2} => x > 1` | action | deadlock 1 | proved as written | yes |
| 5 | `\A x : x \in {1, 2} => x > 1` | value | FALSE | proved | yes |
| 7 | `\A x : x \in {} => FALSE` | invariant | holds | proved as written | yes |
| 7 | `\A x : x \in {} => FALSE` | ASSUME | assumptions hold | proved | yes |
| 7 | `\A x : x \in {} => FALSE` | action | deadlock 3 | proved as written | yes |
| 7 | `\A x : x \in {} => FALSE` | value | TRUE | proved | yes |
| 11 | `\E x : x = 1 /\ n > 0` | invariant | holds | proved as written | yes |
| 11 | `\E x : x = 1 /\ n > 0` | action | deadlock 3 | proved as written | yes |
| 12 | `\E x : x = n` | invariant | holds | proved as written | yes |
| 12 | `\E x : x = n` | action | deadlock 3 | proved as written | yes |
| 16 | `\E x : x = 1 /\ x = 2` | invariant | invariant I 1 | proved as written | yes |
| 16 | `\E x : x = 1 /\ x = 2` | ASSUME | assume FALSE | proved | yes |
| 16 | `\E x : x = 1 /\ x = 2` | action | deadlock 1 | proved as written | yes |
| 16 | `\E x : x = 1 /\ x = 2` | value | FALSE | proved | yes |
| 17 | `\E x : x = 1 /\ x > 0` | invariant | holds | proved as written | yes |
| 17 | `\E x : x = 1 /\ x > 0` | ASSUME | assumptions hold | proved | yes |
| 17 | `\E x : x = 1 /\ x > 0` | action | deadlock 3 | proved as written | yes |
| 17 | `\E x : x = 1 /\ x > 0` | value | TRUE | proved | yes |
| 31 | `~(\E x : x = 1)` | invariant | invariant I 1 | proved as written | yes |
| 31 | `~(\E x : x = 1)` | ASSUME | assume FALSE | proved | yes |
| 31 | `~(\E x : x = 1)` | action | deadlock 1 | proved as written | yes |
| 31 | `~(\E x : x = 1)` | value | FALSE | proved | yes |
| 36 | `LET x == 2 IN \E x : x = 3` | ASSUME | assumptions hold | proved | yes |
| 36 | `LET x == 2 IN \E x : x = 3` | value | TRUE | proved | yes |
| 39 | `LET y == 1 IN \E x : x = y` | invariant | holds | proved as written | yes |
| 39 | `LET y == 1 IN \E x : x = y` | ASSUME | assumptions hold | proved | yes |
| 39 | `LET y == 1 IN \E x : x = y` | action | deadlock 3 | proved as written | yes |
| 39 | `LET y == 1 IN \E x : x = y` | value | TRUE | proved | yes |
| 41 | `LET x == 2 IN \E x : x = 2` | ASSUME | assumptions hold | proved | yes |
| 41 | `LET x == 2 IN \E x : x = 2` | value | TRUE | proved | yes |
| 82 | `\E x : x = <<1>>[2]` | invariant | holds | proved as written | yes |
| 82 | `\E x : x = <<1>>[2]` | ASSUME | assumptions hold | proved | yes |
| 82 | `\E x : x = <<1>>[2]` | action | deadlock 3 | proved as written | yes |
| 82 | `\E x : x = <<1>>[2]` | value | TRUE | proved | yes |
| 83 | `\E x : x = 1 \div 0` | invariant | holds | proved as written | yes |
| 83 | `\E x : x = 1 \div 0` | ASSUME | assumptions hold | proved | yes |
| 83 | `\E x : x = 1 \div 0` | action | deadlock 3 | proved as written | yes |
| 83 | `\E x : x = 1 \div 0` | value | TRUE | proved | yes |
| 84 | `\E x : x = 1 /\ (1 \div 0) = (1 \div 0)` | invariant | holds | proved as written | yes |
| 84 | `\E x : x = 1 /\ (1 \div 0) = (1 \div 0)` | ASSUME | assumptions hold | proved | yes |
| 84 | `\E x : x = 1 /\ (1 \div 0) = (1 \div 0)` | action | deadlock 3 | proved as written | yes |
| 84 | `\E x : x = 1 /\ (1 \div 0) = (1 \div 0)` | value | TRUE | proved | yes |
| 88 | `\E x : x = n /\ x # n` | invariant | invariant I 1 | proved as written | yes |
| 88 | `\E x : x = n /\ x # n` | action | deadlock 1 | proved as written | yes |
| 89 | `\E x : x \in {1, 2} /\ x = 3` | invariant | invariant I 1 | proved as written | yes |
| 89 | `\E x : x \in {1, 2} /\ x = 3` | ASSUME | assume FALSE | proved | yes |
| 89 | `\E x : x \in {1, 2} /\ x = 3` | action | deadlock 1 | proved as written | yes |
| 89 | `\E x : x \in {1, 2} /\ x = 3` | value | FALSE | proved | yes |
| 91 | `\E x : x = 1 /\ \E y : y = x + 1` | invariant | holds | proved as written | yes |
| 91 | `\E x : x = 1 /\ \E y : y = x + 1` | ASSUME | assumptions hold | proved | yes |
| 91 | `\E x : x = 1 /\ \E y : y = x + 1` | action | deadlock 3 | proved as written | yes |
| 91 | `\E x : x = 1 /\ \E y : y = x + 1` | value | TRUE | proved | yes |
| 94 | `\E x : x = CHOOSE y : y \in {}` | invariant | holds | proved as written | yes |
| 94 | `\E x : x = CHOOSE y : y \in {}` | ASSUME | assumptions hold | proved | yes |
| 94 | `\E x : x = CHOOSE y : y \in {}` | action | deadlock 3 | proved as written | yes |
| 94 | `\E x : x = CHOOSE y : y \in {}` | value | TRUE | proved | yes |
| 98 | `\E x : x \in {} /\ TRUE` | invariant | invariant I 1 | proved as written | yes |
| 98 | `\E x : x \in {} /\ TRUE` | ASSUME | assume FALSE | proved | yes |
| 98 | `\E x : x \in {} /\ TRUE` | action | deadlock 1 | proved as written | yes |
| 98 | `\E x : x \in {} /\ TRUE` | value | FALSE | proved | yes |
| 99 | `\E x : x = 1 /\ (CHOOSE y : y = x + 1) = 2` | invariant | holds | proved as written | yes |
| 99 | `\E x : x = 1 /\ (CHOOSE y : y = x + 1) = 2` | ASSUME | assumptions hold | proved | yes |
| 99 | `\E x : x = 1 /\ (CHOOSE y : y = x + 1) = 2` | action | deadlock 3 | proved as written | yes |
| 99 | `\E x : x = 1 /\ (CHOOSE y : y = x + 1) = 2` | value | TRUE | proved | yes |

78 definite answers, 0 uncovered; 186 answers unknown/undefined/error (open, count as covered; in the raw outputs).

#### Row 6: unbounded CHOOSE

| # | input | position | model answer | proof line | covered? |
|---|---|---|---|---|---|
| 51 | `(CHOOSE x : TRUE) = (CHOOSE x : TRUE)` | invariant | holds | not proved: CHOOSE x : TRUE is not of the fragment | **NO** |
| 51 | `(CHOOSE x : TRUE) = (CHOOSE x : TRUE)` | ASSUME | assumptions hold | not proved: CHOOSE x : TRUE is not of the fragment | **NO** |
| 51 | `(CHOOSE x : TRUE) = (CHOOSE x : TRUE)` | action | deadlock 3 | not proved: CHOOSE x : TRUE in the next-state action is not of the fragment | **NO** |
| 51 | `(CHOOSE x : TRUE) = (CHOOSE x : TRUE)` | value | TRUE | not proved: not of the fragment | **NO** |
| 53 | `(CHOOSE x : x = 1) = 1` | invariant | holds | proved as written | yes |
| 53 | `(CHOOSE x : x = 1) = 1` | ASSUME | assumptions hold | proved | yes |
| 53 | `(CHOOSE x : x = 1) = 1` | action | deadlock 3 | proved as written | yes |
| 53 | `(CHOOSE x : x = 1) = 1` | value | TRUE | proved | yes |
| 54 | `(CHOOSE x : x = 1) = (CHOOSE y : y = 1)` | invariant | holds | proved as written | yes |
| 54 | `(CHOOSE x : x = 1) = (CHOOSE y : y = 1)` | ASSUME | assumptions hold | proved | yes |
| 54 | `(CHOOSE x : x = 1) = (CHOOSE y : y = 1)` | action | deadlock 3 | proved as written | yes |
| 54 | `(CHOOSE x : x = 1) = (CHOOSE y : y = 1)` | value | TRUE | proved | yes |
| 56 | `(CHOOSE x : x \in {1} /\ x > 0) = 1` | invariant | holds | proved as written | yes |
| 56 | `(CHOOSE x : x \in {1} /\ x > 0) = 1` | ASSUME | assumptions hold | proved as written | yes |
| 56 | `(CHOOSE x : x \in {1} /\ x > 0) = 1` | action | deadlock 3 | proved as written | yes |
| 56 | `(CHOOSE x : x \in {1} /\ x > 0) = 1` | value | TRUE | proved | yes |
| 57 | `(CHOOSE x : x \in {1, 2} /\ x > 1) = 2` | invariant | holds | proved as written | yes |
| 57 | `(CHOOSE x : x \in {1, 2} /\ x > 1) = 2` | ASSUME | assumptions hold | proved as written | yes |
| 57 | `(CHOOSE x : x \in {1, 2} /\ x > 1) = 2` | action | deadlock 3 | proved as written | yes |
| 57 | `(CHOOSE x : x \in {1, 2} /\ x > 1) = 2` | value | TRUE | proved | yes |
| 63 | `(CHOOSE x : x = n) = n` | invariant | holds | proved as written | yes |
| 63 | `(CHOOSE x : x = n) = n` | action | deadlock 3 | proved as written | yes |
| 64 | `(CHOOSE x : x = x) = (CHOOSE x : x = x)` | invariant | holds | not proved: CHOOSE x : x = x is not of the fragment | **NO** |
| 64 | `(CHOOSE x : x = x) = (CHOOSE x : x = x)` | ASSUME | assumptions hold | not proved: CHOOSE x : x = x is not of the fragment | **NO** |
| 64 | `(CHOOSE x : x = x) = (CHOOSE x : x = x)` | action | deadlock 3 | not proved: CHOOSE x : x = x in the next-state action is not of the fragment | **NO** |
| 64 | `(CHOOSE x : x = x) = (CHOOSE x : x = x)` | value | TRUE | not proved: not of the fragment | **NO** |
| 66 | `(CHOOSE x : x # x) = (CHOOSE x : x # x)` | invariant | holds | not proved: CHOOSE x : x # x is not of the fragment | **NO** |
| 66 | `(CHOOSE x : x # x) = (CHOOSE x : x # x)` | ASSUME | assumptions hold | not proved: CHOOSE x : x # x is not of the fragment | **NO** |
| 66 | `(CHOOSE x : x # x) = (CHOOSE x : x # x)` | action | deadlock 3 | not proved: CHOOSE x : x # x in the next-state action is not of the fragment | **NO** |
| 66 | `(CHOOSE x : x # x) = (CHOOSE x : x # x)` | value | TRUE | not proved: not of the fragment | **NO** |
| 68 | `(CHOOSE x : x = 1) + 1 = 2` | invariant | holds | proved as written | yes |
| 68 | `(CHOOSE x : x = 1) + 1 = 2` | ASSUME | assumptions hold | proved | yes |
| 68 | `(CHOOSE x : x = 1) + 1 = 2` | action | deadlock 3 | proved as written | yes |
| 68 | `(CHOOSE x : x = 1) + 1 = 2` | value | TRUE | proved | yes |
| 69 | `[i \in {1, 2} |-> CHOOSE x : x = i][1] = 1` | invariant | holds | proved as written | yes |
| 69 | `[i \in {1, 2} |-> CHOOSE x : x = i][1] = 1` | ASSUME | assumptions hold | proved | yes |
| 69 | `[i \in {1, 2} |-> CHOOSE x : x = i][1] = 1` | action | deadlock 3 | proved as written | yes |
| 69 | `[i \in {1, 2} |-> CHOOSE x : x = i][1] = 1` | value | TRUE | proved | yes |
| 70 | `[i \in {1} |-> CHOOSE x : x = 1] = [i \in {1} |-> 1]` | invariant | holds | proved as written | yes |
| 70 | `[i \in {1} |-> CHOOSE x : x = 1] = [i \in {1} |-> 1]` | ASSUME | assumptions hold | proved | yes |
| 70 | `[i \in {1} |-> CHOOSE x : x = 1] = [i \in {1} |-> 1]` | action | deadlock 3 | proved as written | yes |
| 70 | `[i \in {1} |-> CHOOSE x : x = 1] = [i \in {1} |-> 1]` | value | TRUE | proved | yes |
| 71 | `(CHOOSE f : f = [i \in {1} |-> 1])[1] = 1` | invariant | holds | proved as written | yes |
| 71 | `(CHOOSE f : f = [i \in {1} |-> 1])[1] = 1` | ASSUME | assumptions hold | proved | yes |
| 71 | `(CHOOSE f : f = [i \in {1} |-> 1])[1] = 1` | action | deadlock 3 | proved as written | yes |
| 71 | `(CHOOSE f : f = [i \in {1} |-> 1])[1] = 1` | value | TRUE | proved | yes |
| 73 | `<<CHOOSE x : x = 1>> = <<1>>` | invariant | holds | proved as written | yes |
| 73 | `<<CHOOSE x : x = 1>> = <<1>>` | ASSUME | assumptions hold | proved | yes |
| 73 | `<<CHOOSE x : x = 1>> = <<1>>` | action | deadlock 3 | proved as written | yes |
| 73 | `<<CHOOSE x : x = 1>> = <<1>>` | value | TRUE | proved | yes |
| 74 | `[a |-> CHOOSE x : x = 1].a = 1` | invariant | holds | proved as written | yes |
| 74 | `[a |-> CHOOSE x : x = 1].a = 1` | ASSUME | assumptions hold | proved | yes |
| 74 | `[a |-> CHOOSE x : x = 1].a = 1` | action | deadlock 3 | proved as written | yes |
| 74 | `[a |-> CHOOSE x : x = 1].a = 1` | value | TRUE | proved | yes |
| 75 | `LET x == 1 IN (CHOOSE x : x = 2) = 2` | ASSUME | assumptions hold | proved | yes |
| 75 | `LET x == 1 IN (CHOOSE x : x = 2) = 2` | value | TRUE | proved | yes |
| 76 | `(CHOOSE x : x = 1) = (CHOOSE x : x = 2)` | invariant | invariant I 1 | proved as written | yes |
| 76 | `(CHOOSE x : x = 1) = (CHOOSE x : x = 2)` | ASSUME | assume FALSE | proved | yes |
| 76 | `(CHOOSE x : x = 1) = (CHOOSE x : x = 2)` | action | deadlock 1 | proved as written | yes |
| 76 | `(CHOOSE x : x = 1) = (CHOOSE x : x = 2)` | value | FALSE | proved | yes |
| 101 | `(CHOOSE x : x \in {}) = (CHOOSE x : x \in {})` | invariant | holds | not proved: CHOOSE x : x \in {} is not of the fragment | **NO** |
| 101 | `(CHOOSE x : x \in {}) = (CHOOSE x : x \in {})` | ASSUME | assumptions hold | not proved: CHOOSE x : x \in {} is not of the fragment | **NO** |
| 101 | `(CHOOSE x : x \in {}) = (CHOOSE x : x \in {})` | action | deadlock 3 | not proved: CHOOSE x : x \in {} in the next-state action is not of the fragment | **NO** |
| 101 | `(CHOOSE x : x \in {}) = (CHOOSE x : x \in {})` | value | TRUE | not proved: not of the fragment | **NO** |
| 103 | `(CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat)` | invariant | holds | not proved: CHOOSE x : x \in Nat is not of the fragment | **NO** |
| 103 | `(CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat)` | ASSUME | assumptions hold | not proved: CHOOSE x : x \in Nat is not of the fragment | **NO** |
| 103 | `(CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat)` | action | deadlock 3 | not proved: CHOOSE x : x \in Nat in the next-state action is not of the fragment | **NO** |
| 103 | `(CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat)` | value | TRUE | not proved: not of the fragment | **NO** |
| 106 | `(CHOOSE x : TRUE) # (CHOOSE x : TRUE)` | invariant | invariant I 1 | not proved: CHOOSE x : TRUE is not of the fragment | **NO** |
| 106 | `(CHOOSE x : TRUE) # (CHOOSE x : TRUE)` | ASSUME | assume FALSE | not proved: CHOOSE x : TRUE is not of the fragment | **NO** |
| 106 | `(CHOOSE x : TRUE) # (CHOOSE x : TRUE)` | action | deadlock 1 | not proved: CHOOSE x : TRUE in the next-state action is not of the fragment | **NO** |
| 106 | `(CHOOSE x : TRUE) # (CHOOSE x : TRUE)` | value | FALSE | not proved: not of the fragment | **NO** |
| 109 | `(CHOOSE x : x = <<1>>[2]) = <<1>>[2]` | invariant | holds | proved as written | yes |
| 109 | `(CHOOSE x : x = <<1>>[2]) = <<1>>[2]` | ASSUME | assumptions hold | proved | yes |
| 109 | `(CHOOSE x : x = <<1>>[2]) = <<1>>[2]` | action | deadlock 3 | proved as written | yes |
| 109 | `(CHOOSE x : x = <<1>>[2]) = <<1>>[2]` | value | TRUE | proved | yes |

76 definite answers, 24 uncovered; 74 answers unknown/undefined/error (open, count as covered; in the raw outputs).

#### Controls (bounded forms, rows 3 and 5)

| # | input | position | model answer | proof line | covered? |
|---|---|---|---|---|---|
| 79 | `\E x \in {1, 2} : x > 1` | invariant | holds | proved as written | yes |
| 79 | `\E x \in {1, 2} : x > 1` | ASSUME | assumptions hold | proved as written | yes |
| 79 | `\E x \in {1, 2} : x > 1` | action | deadlock 3 | proved as written | yes |
| 79 | `\E x \in {1, 2} : x > 1` | value | TRUE | proved | yes |
| 80 | `\A x \in {1, 2} : x > 1` | invariant | invariant I 1 | proved as written | yes |
| 80 | `\A x \in {1, 2} : x > 1` | ASSUME | assume FALSE | proved as written | yes |
| 80 | `\A x \in {1, 2} : x > 1` | action | deadlock 1 | proved as written | yes |
| 80 | `\A x \in {1, 2} : x > 1` | value | FALSE | proved | yes |
| 81 | `(CHOOSE x \in {1, 2} : x > 1) = 2` | invariant | holds | proved as written | yes |
| 81 | `(CHOOSE x \in {1, 2} : x > 1) = 2` | ASSUME | assumptions hold | proved as written | yes |
| 81 | `(CHOOSE x \in {1, 2} : x > 1) = 2` | action | deadlock 3 | proved as written | yes |
| 81 | `(CHOOSE x \in {1, 2} : x > 1) = 2` | value | TRUE | proved | yes |

12 definite answers, 0 uncovered; 0 answers unknown/undefined/error (open, count as covered; in the raw outputs).

#### Row 47: ASSUME (ASSUME position only)

| # | input | model answer | proof line | covered? | charged to |
|---|---|---|---|---|---|
| 2 | `\E x : x = 1` | assumptions hold | proved | yes |  |
| 3 | `\E x : x \in {1, 2} /\ x > 1` | assumptions hold | proved | yes |  |
| 4 | `\A x : x \in {1, 2} => x > 0` | assumptions hold | proved | yes |  |
| 5 | `\A x : x \in {1, 2} => x > 1` | assume FALSE | proved | yes |  |
| 7 | `\A x : x \in {} => FALSE` | assumptions hold | proved | yes |  |
| 16 | `\E x : x = 1 /\ x = 2` | assume FALSE | proved | yes |  |
| 17 | `\E x : x = 1 /\ x > 0` | assumptions hold | proved | yes |  |
| 31 | `~(\E x : x = 1)` | assume FALSE | proved | yes |  |
| 36 | `LET x == 2 IN \E x : x = 3` | assumptions hold | proved | yes |  |
| 39 | `LET y == 1 IN \E x : x = y` | assumptions hold | proved | yes |  |
| 41 | `LET x == 2 IN \E x : x = 2` | assumptions hold | proved | yes |  |
| 51 | `(CHOOSE x : TRUE) = (CHOOSE x : TRUE)` | assumptions hold | not proved: CHOOSE x : TRUE is not of the fragment | **NO** | row 6 |
| 53 | `(CHOOSE x : x = 1) = 1` | assumptions hold | proved | yes |  |
| 54 | `(CHOOSE x : x = 1) = (CHOOSE y : y = 1)` | assumptions hold | proved | yes |  |
| 56 | `(CHOOSE x : x \in {1} /\ x > 0) = 1` | assumptions hold | proved as written | yes |  |
| 57 | `(CHOOSE x : x \in {1, 2} /\ x > 1) = 2` | assumptions hold | proved as written | yes |  |
| 64 | `(CHOOSE x : x = x) = (CHOOSE x : x = x)` | assumptions hold | not proved: CHOOSE x : x = x is not of the fragment | **NO** | row 6 |
| 66 | `(CHOOSE x : x # x) = (CHOOSE x : x # x)` | assumptions hold | not proved: CHOOSE x : x # x is not of the fragment | **NO** | row 6 |
| 68 | `(CHOOSE x : x = 1) + 1 = 2` | assumptions hold | proved | yes |  |
| 69 | `[i \in {1, 2} |-> CHOOSE x : x = i][1] = 1` | assumptions hold | proved | yes |  |
| 70 | `[i \in {1} |-> CHOOSE x : x = 1] = [i \in {1} |-> 1]` | assumptions hold | proved | yes |  |
| 71 | `(CHOOSE f : f = [i \in {1} |-> 1])[1] = 1` | assumptions hold | proved | yes |  |
| 73 | `<<CHOOSE x : x = 1>> = <<1>>` | assumptions hold | proved | yes |  |
| 74 | `[a |-> CHOOSE x : x = 1].a = 1` | assumptions hold | proved | yes |  |
| 75 | `LET x == 1 IN (CHOOSE x : x = 2) = 2` | assumptions hold | proved | yes |  |
| 76 | `(CHOOSE x : x = 1) = (CHOOSE x : x = 2)` | assume FALSE | proved | yes |  |
| 79 | `\E x \in {1, 2} : x > 1` | assumptions hold | proved as written | yes |  |
| 80 | `\A x \in {1, 2} : x > 1` | assume FALSE | proved as written | yes |  |
| 81 | `(CHOOSE x \in {1, 2} : x > 1) = 2` | assumptions hold | proved as written | yes |  |
| 82 | `\E x : x = <<1>>[2]` | assumptions hold | proved | yes |  |
| 83 | `\E x : x = 1 \div 0` | assumptions hold | proved | yes |  |
| 84 | `\E x : x = 1 /\ (1 \div 0) = (1 \div 0)` | assumptions hold | proved | yes |  |
| 89 | `\E x : x \in {1, 2} /\ x = 3` | assume FALSE | proved | yes |  |
| 91 | `\E x : x = 1 /\ \E y : y = x + 1` | assumptions hold | proved | yes |  |
| 94 | `\E x : x = CHOOSE y : y \in {}` | assumptions hold | proved | yes |  |
| 98 | `\E x : x \in {} /\ TRUE` | assume FALSE | proved | yes |  |
| 99 | `\E x : x = 1 /\ (CHOOSE y : y = x + 1) = 2` | assumptions hold | proved | yes |  |
| 101 | `(CHOOSE x : x \in {}) = (CHOOSE x : x \in {})` | assumptions hold | not proved: CHOOSE x : x \in {} is not of the fragment | **NO** | row 6 |
| 103 | `(CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat)` | assumptions hold | not proved: CHOOSE x : x \in Nat is not of the fragment | **NO** | row 6 |
| 106 | `(CHOOSE x : TRUE) # (CHOOSE x : TRUE)` | assume FALSE | not proved: CHOOSE x : TRUE is not of the fragment | **NO** | row 6 |
| 109 | `(CHOOSE x : x = <<1>>[2]) = <<1>>[2]` | assumptions hold | proved | yes |  |

41 definite ASSUME answers, 6 uncovered; 63 open.

#### Summary

- row 4: 78 definite, 0 uncovered, 186 open. Uncovered: none
- row 6: 76 definite, 24 uncovered, 74 open. Uncovered: #51 (CHOOSE x : TRUE) = (CHOOSE x : TRUE) [invariant]; #51 (CHOOSE x : TRUE) = (CHOOSE x : TRUE) [ASSUME]; #51 (CHOOSE x : TRUE) = (CHOOSE x : TRUE) [action]; #51 (CHOOSE x : TRUE) = (CHOOSE x : TRUE) [value]; #64 (CHOOSE x : x = x) = (CHOOSE x : x = x) [invariant]; #64 (CHOOSE x : x = x) = (CHOOSE x : x = x) [ASSUME]; #64 (CHOOSE x : x = x) = (CHOOSE x : x = x) [action]; #64 (CHOOSE x : x = x) = (CHOOSE x : x = x) [value]; #66 (CHOOSE x : x # x) = (CHOOSE x : x # x) [invariant]; #66 (CHOOSE x : x # x) = (CHOOSE x : x # x) [ASSUME]; #66 (CHOOSE x : x # x) = (CHOOSE x : x # x) [action]; #66 (CHOOSE x : x # x) = (CHOOSE x : x # x) [value]; #101 (CHOOSE x : x \in {}) = (CHOOSE x : x \in {}) [invariant]; #101 (CHOOSE x : x \in {}) = (CHOOSE x : x \in {}) [ASSUME]; #101 (CHOOSE x : x \in {}) = (CHOOSE x : x \in {}) [action]; #101 (CHOOSE x : x \in {}) = (CHOOSE x : x \in {}) [value]; #103 (CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat) [invariant]; #103 (CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat) [ASSUME]; #103 (CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat) [action]; #103 (CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat) [value]; #106 (CHOOSE x : TRUE) # (CHOOSE x : TRUE) [invariant]; #106 (CHOOSE x : TRUE) # (CHOOSE x : TRUE) [ASSUME]; #106 (CHOOSE x : TRUE) # (CHOOSE x : TRUE) [action]; #106 (CHOOSE x : TRUE) # (CHOOSE x : TRUE) [value]
- row control: 12 definite, 0 uncovered, 0 open. Uncovered: none
- row 47: 41 definite, 6 uncovered, 63 open. Uncovered: #51 (CHOOSE x : TRUE) = (CHOOSE x : TRUE) [ASSUME]; #64 (CHOOSE x : x = x) = (CHOOSE x : x = x) [ASSUME]; #66 (CHOOSE x : x # x) = (CHOOSE x : x # x) [ASSUME]; #101 (CHOOSE x : x \in {}) = (CHOOSE x : x \in {}) [ASSUME]; #103 (CHOOSE x : x \in Nat) = (CHOOSE x : x \in Nat) [ASSUME]; #106 (CHOOSE x : TRUE) # (CHOOSE x : TRUE) [ASSUME]
