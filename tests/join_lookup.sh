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
docker rm -f $net >/dev/null
docker network rm $net >/dev/null
exit $failed
