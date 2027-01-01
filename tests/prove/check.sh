#!/bin/sh
# A module with a `\* rejects:` line is one `manyan-sem prove` refuses, saying
# so. Each other module here: `manyan-sem prove` writes its .lean as committed, the
# file builds, the steps it leaves open (a `sorry`) are those its
# `\* open:` line names, each named theorem is assembled of its steps
# (`<Thm>_holds`) unless its `\* unread:` line names it, and each theorem of
# the specification (`<Thm>_spec`, `<Thm>_toLtl`) rests on Lean's three axioms
# alone just when none is. `NAME.check.lean`, if there is one, is checked
# after the module's file: what else must hold of it. A premise `h_*` of a
# `<Thm>_spec` or `<Thm>_toLtl` is witnessed there, so that no theorem rests
# on premises none meet: a `#guard` (of its two sides, as written, with
# `premise.lean`) or an `example` on a line that names it. Those guards are
# written by `guards.py` from the theorems' premises, between the file's
# `-- premises` and `-- end premises`; other lines are by hand.
# Each module is checked by a process of its own, JOBS at a time, each Lean process capped at
# LEAN_MB megabytes (default 3500: the 16 GB of CI's runner over its 4 cores). A module whose
# Lean needs more has a `\* lean-mb: N` line (ChunkBig peaks at 5.1 GB).
# JOBS defaults to the fewer of the cores (getconf _NPROCESSORS_ONLN) and the physical memory in
# MB (MemTotal of /proc/meminfo, `sysctl -n hw.memsize` on macOS) over 4000, and to 1 at least;
# an explicit JOBS is used as it is.
# What each module prints comes out in the order of the modules, then the peak memory of each
# Lean process, so that the cap is measured. PROVE_SHARD=I/N checks every Nth module from the Ith
# (I from 0 to N-1), a job of CI's matrix.
# Usage, from the repository root: tests/prove/check.sh SEM
LEAN_MB=${LEAN_MB:-3500}
if [ "$1" != one ]; then
  shard=${PROVE_SHARD:-0/1}
  case $shard in */*) i=${shard%%/*}; n=${shard#*/};; *) i=x; n=x;; esac
  for v in "$i" "$n"; do case $v in ''|*[!0-9]*) n=0;; esac; done
  [ "$n" -gt 0 ] && [ "$i" -lt "$n" ] ||
    { echo "PROVE_SHARD=$shard: want I/N, integers with N > 0 and I from 0 to N-1, so that N shards cover every module" >&2; exit 1; }
  if [ -z "$JOBS" ]; then
    JOBS=$(getconf _NPROCESSORS_ONLN)
    if [ -r /proc/meminfo ]; then mb=$(awk '/^MemTotal:/ { print int($2 / 1024) }' /proc/meminfo)
    else mb=$(($(sysctl -n hw.memsize) / 1048576)); fi
    [ $((mb / 4000)) -lt "$JOBS" ] && JOBS=$((mb / 4000))
    [ "$JOBS" -ge 1 ] || JOBS=1
  fi
  echo "JOBS=$JOBS"
  tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
  ls tests/prove/*.tla | awk -v i="$i" -v n="$n" '(NR - 1) % n == i' > "$tmp/modules"
  # a worker killed before its exit trap leaves no .fail: xargs then exits non-zero
  fail=0
  xargs -P "$JOBS" -n1 sh "$0" one "$1" "$tmp" < "$tmp/modules" || fail=1
  for t in $(cat "$tmp/modules"); do
    m=$(basename "$t" .tla)
    cat "$tmp/$m.out" && [ ! -e "$tmp/$m.fail" ] || fail=1
  done
  for f in "$tmp"/*.rss; do [ -e "$f" ] && echo "peak RSS $(basename "$f" .rss): $(cat "$f") MB"; done
  exit $fail
fi
SEM=$2; tmp=$3; t=$4; fail=0; m=$(basename "$t" .tla)
exec > "$tmp/$m.out" 2>&1
trap '[ $fail = 0 ] || touch "$tmp/$m.fail"' EXIT
l=tests/prove/$m.lean
mem=$(sed -n 's/^\\\* lean-mb: *//p' "$t"); mem=${mem:-$LEAN_MB}
why=$(sed -n 's/^\\\* rejects: *//p' "$t")
if [ -n "$why" ]; then
  err=$("$SEM" prove "$t" 2>&1 >/dev/null) && { echo "$m: exit 0"; fail=1; }
  echo "$err" | grep -qF "$why" || { echo "$m: not rejected: $why"; fail=1; }
  [ -z "$("$SEM" prove "$t" 2>/dev/null)" ] || { echo "$m: rejected, but wrote a file"; fail=1; }
fi
[ -f "$l" ] || exit 0
"$SEM" prove "$t" | diff -u "$l" - || fail=1
for n in $(sed -nE 's/^(THEOREM|LEMMA|PROPOSITION|COROLLARY) +([A-Za-z0-9_]+) *==.*/\2/p' "$t"); do
  grep -q "^theorem ${n}_holds " "$l" || grep -q "^\\\\\* unread:.* $n\b" "$t" ||
    { echo "$m: no ${n}_holds"; fail=1; }
done
c=tests/prove/$m.check.lean
[ -f "$c" ] && { python3 -I tests/prove/guards.py "$l" "$c" | diff -u "$c" - || fail=1; }
hs=$(awk '/^theorem /{p=0} /^theorem [A-Za-z0-9_]*_(spec|toLtl) /{p=1} p && /^    \(h_[A-Za-z0-9_]+ :/{sub(/^ *\(/, ""); print $1} /∃ f/{p=0}' "$l" | sort -u)
# without its block, guards.py would leave the check file as it is
[ -z "$hs" ] || grep -qx -e '-- premises' "$c" 2>/dev/null || { echo "$m: no -- premises block in $c"; fail=1; }
for h in $hs; do
  grep -E '^(#guard|example)' "$c" 2>/dev/null | grep -qw "$h" || { echo "$m: no witness of $h in $c"; fail=1; }
done
out=$({ cat "$l"; [ -f "$c" ] && cat tests/prove/premise.lean "$c"; grep -oE '^theorem [A-Za-z0-9_]*_(spec|toLtl)' "$l" | sed "s/^theorem /#print axioms $m./"; } |
  python3 -I tests/prove/rss.py "$tmp/$m.rss" lake env lean -M "$mem" --stdin 2>&1) ||
  { echo "$m: lean exited $?: $out" | head -5; fail=1; }
echo "$out" | grep -q 'error' && { echo "$m: $out" | grep -A5 error; fail=1; }
open=$(echo "$out" | sed -n 's/^<stdin>:\([0-9]*\):.*declaration uses .sorry.*/\1/p' |
  while read -r n; do sed -n "${n}p" "$l" | awk '{print $2}'; done | tr '\n' ' ' | sed 's/ $//')
# each theorem read (a claim of its own or of its steps) is assembled: of its steps, and as written
for b in $(sed -n 's/^def claim_\([A-Za-z0-9]*\).*/\1/p' "$l" | sort -u); do
  grep -q "^\\\\\* unread:.* $b\b" "$t" ||
  { grep -q "^theorem ${b}_steps " "$l" && grep -q "^theorem ${b}_holds " "$l"; } ||
    { echo "$m: $b has no ${b}_steps or ${b}_holds"; fail=1; }
done
want=$(sed -n 's/^\\\* open: *//p' "$t")
[ "$open" = "$want" ] || { echo "$m: open '$open', expected '$want'"; fail=1; }
closed=$(echo "$out" | grep -cE "_(spec|toLtl)' depends on axioms: \[propext, Classical.choice, Quot.sound\]")
specs=$(grep -cE '^theorem [A-Za-z0-9_]*_(spec|toLtl)' "$l")
# an open step leaves its theorem unproved; a theorem of a module it extends, cited, may be proved
proved=0
for w in $want; do
  echo "$out" | grep -qE "[.]${w%%_*}_(spec|toLtl)' depends on axioms: \[propext, Classical.choice, Quot.sound\]" && proved=1
done
if [ -z "$want" ]; then [ "$closed" = "$specs" ]; else [ "$proved" = 0 ]; fi ||
  { echo "$m: $closed of $specs theorems proved, open: '$want'"; fail=1; }
