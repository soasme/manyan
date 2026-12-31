#!/bin/sh
# Probe: install CommunityModules and React.tla with tlasm, check specs that EXTEND them
# in every way a user can. Usage: probe.sh MANYAN_BINARY WORKDIR > out/results.tsv
# Output: one line per run: spec, way, exit code, first error lines.
M=$1; W=$2; HERE=$(cd "$(dirname "$0")" && pwd)
SPECS="FSE Fn Seq SeqBad IO MissedUpdate Both"
rm -rf "$W"; mkdir -p "$W/proj"; cd "$W/proj" || exit 1
cp "$HERE"/specs/* .
"$M" -add https://github.com/tlaplus/CommunityModules || echo "ADD CommunityModules rc=$?"
"$M" -add https://github.com/soasme/React.tla || echo "ADD React rc=$?"
JAR=$(ls -d "${MANYAN_BACKENDS:-$HOME/.local/share/manyan/backends}"/tlc/*/tlc/lib/tla2tools.jar | tail -1)

# run SPEC WAY CMD...: record exit code and the first lines of output that look like an error
run() {
  s=$1; w=$2; shift 2
  "$@" > "$W/out.txt" 2>&1; rc=$?
  e=$(grep -m3 -E '^(Error|Semantic errors|manyan:|\*\*\*|Unknown|java|Exception|Fatal|Warning: .*(not visible|module))|not found|Could not|cannot' "$W/out.txt" | tr '\n\t' '  ' | cut -c1-300)
  v=$(grep -m1 -E 'No error has been found|is violated|Deadlock reached|Temporal properties were violated|The outcome is: [A-Za-z]+|Model checking completed' "$W/out.txt" | cut -c1-80)
  printf '%s\t%s\t%s\t%s\t%s\n' "$s" "$w" "$rc" "$v" "$e"
}
cd "$W/proj"
for s in $SPECS; do
  run $s native          "$M" $s
  (cd "$W" && run $s native-parent "$M" proj/$s)
  [ $s = IO ] && run $s native-allow-io "$M" -allow-io $s
  run $s backend-tlc     "$M" -backend tlc $s
  (cd "$W" && run $s backend-tlc-parent "$M" -backend tlc proj/$s)
  run $s backend-tlc-rs  "$M" -backend tlc-rs $s
  run $s backend-apalache "$M" -backend apalache -length 3 -inv Inv $s
  run $s bare-tlc        java -cp "$JAR" -DTLA-Library=tlasm_modules tlc2.TLC $s
done
# which jars does tlasm_modules hold for bare TLC?
echo "jars in tlasm_modules: $(ls tlasm_modules | grep -c '\.jar$')"
rm -rf tlasm_modules
run - sync-frozen "$M" -sync -frozen
for s in $SPECS; do run $s native-after-sync "$M" $s; done

# the packages: -add, then a native check, each in a fresh project
cd "$W"
for p in python npm rust; do
  case $p in
    python) X=${PY_MANYAN:-} ;;
    npm)    X=${NPM_MANYAN:-} ;;
    rust)   X=${RS_MANYAN:-} ;;
  esac
  [ -n "$X" ] || { printf '%s\tpackage\t-\tnot installed\t\n' $p; continue; }
  rm -rf "pk-$p"; mkdir "pk-$p"; cp "$HERE"/specs/FSE.* "$HERE"/specs/Fn.* "$HERE"/specs/MissedUpdate.* "pk-$p/"; cd "pk-$p"
  run - "$p-add-cm" "$X" -add https://github.com/tlaplus/CommunityModules
  run - "$p-add-react" "$X" -add https://github.com/soasme/React.tla
  for s in FSE Fn MissedUpdate; do run $s "$p-native" "$X" $s; done
  cd "$W"
done
