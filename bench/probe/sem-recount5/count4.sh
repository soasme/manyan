#!/bin/bash
# usage: count4.sh [proofs.out] : the second number of recount 4, counted as the 657/731 at dc9ace02d.
# A "proved" line is a line of proofs.out that has "proved" and not "not proved". A "not proved" line is
# left out of the denominator when it says the model gave no answer (unknown, cut short, answers no more); every other "not proved" line is a definite claim not proved.
f=${1:-tests/ref/proofs.out}
P=$(grep -c proved "$f"); N=$(grep -c "not proved" "$f")
X=$(grep "not proved" "$f" | grep -c "model says unknown\|cuts its search short\|answers no more")
echo "proved=$((P-N)) not-proved=$N left-out=$X definite=$((P-X)) pct=$(awk "BEGIN{printf \"%.1f\", 100*($P-$N)/($P-$X)}")"
