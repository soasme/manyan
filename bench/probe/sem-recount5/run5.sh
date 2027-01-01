#!/bin/bash
# usage: run5.sh TREE OUTDIR : every probe of recount 4 on the tree TREE (built), outputs in OUTDIR.
T=$(cd "$1" && pwd); O=$2; mkdir -p "$O"; D=$(cd "$(dirname "$0")" && pwd)
export S=$T/.lake/build/bin/manyan-sem
cd "$T"
for f in exprs2 exprs3 exprs4 letop; do
  $S < $D/$f.txt > $O/$f.value.out 2>&1
  $S proof -values < $D/$f.txt > $O/$f.proofvalues.out 2>&1
done
for f in exprs2 exprs3 exprs4 setforms setforms2 setforms3 setforms4 letop kinds extras5; do
  bash $D/runinv.sh $D/$f.txt > $O/$f.inv.out 2>&1
done
for m in Act T1 T2 W2 Hid; do
  $S model $D/$m.tla $D/$m.cfg > $O/$m.model.out 2>&1
  $S proof $D/$m.tla $D/$m.cfg > $O/$m.proof.out 2>&1
done
$S model $D/T1.tla $D/T1s.cfg > $O/T1s.model.out 2>&1
$S proof $D/T1.tla $D/T1s.cfg > $O/T1s.proof.out 2>&1
# modassume: rows 15, 19, 43, 44
M=$O/modassume.out; : > $M
ma(){ bash $D/modassume.sh "$1" "$2" >> $M 2>&1; }
ma 'F(S) == 3 \in S' 'F(Nat)'
ma 'F(S) == 3 \in S' 'F(Int)'
ma 'F(S) == 3 \in S' 'F(Nat) /\ TRUE'
ma 'F(S) == 3 \in S' 'F(Nat \cup {1})'
ma 'F(S) == 3 \in S' 'F({x \in Nat : x > 2})'
ma 'F(S) == 3 \in S' 'LET G(S) == 3 \in S IN G(Nat)'
ma 'F(S) == 3 \in S
G(T) == F(T)' 'G(Nat)'
ma 'F(S) == 3 \in S' 'LET N == Nat IN F(N)'
ma 'At(f, k) == f[k]' 'At([i \in Nat |-> i], 3) = 3'
ma 'Id == [i \in Nat |-> i]
At(f, k) == f[k]' 'At(Id, 3) = 3'
ma '' '[i \in Nat |-> [j \in Nat |-> i + j]][1][2] = 3'
ma 'RECURSIVE g(_)
g(n) == IF n = 0 THEN 5 ELSE g(n - 1) + 1
Ap(h(_), a) == h(a)' 'Ap(g, 3) = 8'
ma 'RECURSIVE g(_)
g(n) == IF n = 0 THEN 5 ELSE g(n - 1) + 1
Ap(h(_), a) == h(a)
Q == Ap(g, 3) = 8' 'Q'
ma 'fib[n \in Nat] == IF n < 2 THEN n ELSE fib[n-1] + fib[n-2]' 'fib = fib'
ma 'RECURSIVE fact(_)
fact1[n \in Nat] == fact[n]
fact[n \in Nat] == IF n = 0 THEN 1 ELSE n * fact[n-1]' 'fact1[3] = 6'
ma 'RECURSIVE R(_)
R(n) == {x \in Nat : x = n \/ ~(x \in R(n + 1))}' '3 \in R(0)'
# proofs.out regenerated with the built binary; exprs, exprs.proofs.out
cd tests/ref
while read -r m u; do [ -z "$u" ] && { echo "$m"; $S proof $m.tla $m.cfg; }; done < models > $O/proofs.out 2>&1
$S < exprs > $O/exprs.out 2>&1
$S proof -values < exprs > $O/exprs.proofs.out 2>&1
for f in proofs exprs exprs.proofs; do diff -q $f.out $O/$f.out > /dev/null && echo "$f.out identical to golden" || echo "$f.out DIFFERS from golden ($(diff $f.out $O/$f.out | grep -c '^[<>]') lines)"; done > $O/golden.txt
