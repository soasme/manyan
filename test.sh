#!/bin/bash
# usage: test.sh sha
export PATH=/tmp/lean/lean-4.34.0-linux/bin:$PATH
CORPUS=/tmp/corpus; LIBS=/tmp/libs
S=$1; cd /home/user/manyan
git checkout -qf $S || exit 1
st=$(date +%s)
lake build > /tmp/out/build_$S.log 2>&1; brc=$?
if [ $brc -ne 0 ]; then
  printf "%s\t%s\t%s\t-\t-\tskip\n" $S $brc $(( $(date +%s)-st )) >> /tmp/out/steps.tsv; exit 0; fi
st=$(date +%s)
/usr/bin/time -v -o /tmp/out/time_$S.txt env LEAN_PATH=$PWD/.lake/build/lib/lean python3 bench/tlapsbench/tlapsbench.py run --corpus $CORPUS --lib $LIBS/tlapm:$LIBS/community --shards 180 --shard 26 --out /tmp/run_$S > /tmp/out/run_$S.log 2>&1
en=$(date +%s)
cp /tmp/run_$S/shard-26.json /tmp/out/shard-26_$S.json 2>/dev/null
rss=$(grep Maximum /tmp/out/time_$S.txt | awk '{print $NF}')
res=$(python3 -I - $S <<'PY'
import json,sys
d=json.load(open('/tmp/out/shard-26_%s.json'%sys.argv[1]))
def find(o,p=''):
    if isinstance(o,dict):
        for k,v in o.items():
            if isinstance(v,list) and any(isinstance(x,str) and 'IsBijectionTransitive' in x for x in v): print(p+'/'+k, end=' ')
            find(v,p+'/'+k)
    elif isinstance(o,list):
        for x in o: find(x,p)
find(d)
PY
)
echo "$S found-in: $res" >> /tmp/out/evidence.txt
case "$res" in *proved*) v=good;; *) v=bad;; esac
printf "%s\t%s\t%s\t%s\t%s\t%s\n" $S $brc $((en-st)) "$rss" "$res" $v >> /tmp/out/steps.tsv
