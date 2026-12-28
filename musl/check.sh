#!/bin/bash
# On the runner: the release job's tests, the release sweep against glibc, and
# the bench, for each of out/manyan-{glibc,musl,mimalloc}.
cd "$(dirname "$0")/.." || exit 1
out=$PWD/out
say() { echo "$*" | tee -a $out/results.txt; }

say "== sizes (bytes, then stripped)"
for b in glibc glibc14 musl mimalloc; do
  cp $out/manyan-$b /tmp/s && strip /tmp/s
  say "$b $(stat -c %s $out/manyan-$b) $(stat -c %s /tmp/s)"
done
say "== bench: best of 5, seconds; columns glibc(gcc13) glibc(gcc14) musl musl+mimalloc; $(nproc) cpus"
for w in 1 4; do
  say "-- -workers $w"
  bench/quick.sh -workers $w $out/manyan-glibc $out/manyan-glibc14 $out/manyan-musl $out/manyan-mimalloc | tee -a $out/results.txt
done
say "== where the slow cases spend their time (perf, -workers 1, self time, top 8)"
command -v perf >/dev/null || sudo apt-get install -y -qq linux-tools-common linux-tools-$(uname -r) >/dev/null 2>&1
for spec in closure tree; do
  d=$(mktemp -d)
  python3 -c "import sys, pathlib; sys.path.insert(0, 'tests'); import spec_runner; spec_runner.stage(pathlib.Path('bench/$spec.tla'), pathlib.Path('$d'))"
  for b in glibc14 musl mimalloc; do
    (cd $d && sudo perf record -q -o $out/$spec-$b.perf $out/manyan-$b -workers 1 -config $spec.cfg $spec >/dev/null 2>&1)
    say "-- $spec $b"
    sudo perf report -i $out/$spec-$b.perf --no-children --sort sym 2>/dev/null | grep -v '^#\|^$' | head -8 | tee -a $out/results.txt
  done
  sudo rm -rf $d $out/$spec-*.perf
done
say "== release job's tests"
for b in glibc musl mimalloc; do
  m=$out/manyan-$b
  n=0
  for t in "spec_runner.py|$m|--strict" "spec_runner.py|$m -workers 4|--strict" "recover_runner.py|$m" "worker_death.py|$m" \
           "limits.py|$m" "tlasm.py|$m" "release_sweep.py|--check|$m"; do
    n=$((n + 1))
    IFS='|' read -ra args <<< "$t"
    timeout 1800 python3 tests/${args[0]} "${args[@]:1}" > $out/test-$b-$n.log 2>&1
    say "$b ${args[0]}${n/#/ #}: exit $? $(tail -1 $out/test-$b-$n.log | cut -c1-120)"
    grep '^FAIL' $out/test-$b-$n.log | head -5 | cut -c1-200 | tee -a $out/results.txt
  done
done
say "== -jit, loaded by the static executable (ubuntu:26.04)"
mkdir -p $out/jit
printf -- "---- MODULE J ----\nEXTENDS Integers\nVARIABLE x, y\nInit == x = 0 /\\\\ y = 0\nNext == x < 600000 /\\\\ x' = x + 1 /\\\\ y' = (y * 7 + x) %% 13\n====\n" > $out/jit/J.tla
printf 'INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n' > $out/jit/J.cfg
for b in glibc musl mimalloc; do
  docker run --rm -e MANYAN_JIT_AFTER=0 -v $out:/io -w /io/jit ubuntu:26.04 sh -c "
    apt-get update -qq && apt-get install -y -qq gcc >/dev/null 2>&1; /io/manyan-$b -jit J > out-$b 2>&1; echo exit \$?" > $out/jit/st-$b
  say "$b -jit: $(cat $out/jit/st-$b); $(grep -m2 -E 'not built or loaded|states generated|rror' $out/jit/out-$b | cut -c1-200 | tr '\n' ' ')"
done
say "== release sweep, every tests/spec model, glibc against each"
for b in musl mimalloc; do
  timeout 3600 python3 tests/release_sweep.py $out/manyan-glibc $out/manyan-$b $out/findings-$b.jsonl > $out/sweep-$b.log 2>&1
  say "sweep $b: exit $? findings $(wc -l < $out/findings-$b.jsonl) | $(tail -2 $out/sweep-$b.log | cut -c1-200 | tr '\n' ' ')"
  head -c 3000 $out/findings-$b.jsonl | tee -a $out/results.txt
done
