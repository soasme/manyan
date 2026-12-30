#!/bin/sh
# -join to a name in other distributions' containers, with a static manyan:
# nothing listens on the port, so it must give up, not crash (#1576).
# Then what it connects to and refuses, on this system (join_address.py).
# Usage: sh tests/join_lookup.sh ./manyan   (needs docker)
set -u
manyan=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
net=manyan-join-$$
docker network create $net >/dev/null || exit 1
docker run -d --rm --name $net --network $net --network-alias peer alpine:3.23 sleep 600 >/dev/null || exit 1
failed=0
python3 "$(dirname "$0")/join_address.py" "$manyan" || failed=1
for image in alpine:3.23 debian:11 fedora:44; do
  docker pull -q $image >/dev/null || exit 1   # its progress is not output
  out=$(docker run --rm --network $net -v "$manyan:/manyan:ro" $image /manyan -join peer:1 2>&1)
  status=$?
  echo "$image: exit $status: $out"
  [ "$out" = "manyan: cannot reach peer:1" ] || failed=1
done
# A -partitions search joined by name: a partition looks the name up again to
# link to the others (#1823). a.localhost is in no hosts file, and loopback.
model=$(mktemp -d)
cat >"$model/P.tla" <<'EOF'
---- MODULE P ----
EXTENDS Naturals
VARIABLES a, b
Init == a = 0 /\ b = 0
Next == \/ a < 99 /\ a' = a + 1 /\ b' = b
        \/ b < 99 /\ b' = b + 1 /\ a' = a
====
EOF
printf 'INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n' >"$model/P.cfg"
for image in alpine:3.23 debian:11 fedora:44; do
  out=$(timeout 120 docker run --rm --init -v "$manyan:/manyan:ro" -v "$model:/model:ro" $image sh -c '
    cd /tmp && cp /model/P.* .
    /manyan -coordinator 4000 -partitions 2 P >out 2>err & c=$!
    /manyan -join a.localhost:4000 >w1 2>&1 & a=$!
    /manyan -join a.localhost:4000 >w2 2>&1 & b=$!
    wait $c; s=$?; wait $a; sa=$?; wait $b; sb=$?
    echo "$s $sa $sb"
    grep -c "linked to each other" err
    grep -o "10000 distinct states found" out
    [ "$s $sa $sb" = "0 0 0" ] && grep -q "linked to each other" err || cat out err w1 w2' 2>&1)
  status=$?
  echo "$image -partitions: exit $status: $out"
  [ "$out" = "0 0 0
1
10000 distinct states found" ] || failed=1
done
rm -rf "$model"
docker rm -f $net >/dev/null
docker network rm $net >/dev/null
exit $failed
