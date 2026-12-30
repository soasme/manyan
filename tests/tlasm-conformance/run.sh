#!/usr/bin/env bash
# run.sh CLIENT [CASE...]: run a tlasm client against the cases (see README.md).
set -u
[ $# -ge 1 ] || { echo "usage: run.sh CLIENT [CASE...]" >&2; exit 2; }
case $1 in */*) client=$(cd "$(dirname "$1")" && pwd)/$(basename "$1") ;; *) client=$(command -v "$1") ;; esac
here=$(cd "$(dirname "$0")" && pwd)
shift
cases=("$@")
[ ${#cases[@]} -gt 0 ] || { for d in "$here"/cases/*/; do cases+=("$(basename "$d")"); done; }
os=posix; case $(uname -s) in MINGW*|MSYS*|CYGWIN*) os=windows ;; esac
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_AUTHOR_DATE="2026-01-01T00:00:00Z" GIT_COMMITTER_DATE="2026-01-01T00:00:00Z"
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_SYSTEM=/dev/null GIT_CONFIG_NOSYSTEM=1
failed=0 passed=0 known=0 skipped=0

# A tree's files and their checksums, to see that a command changed nothing.
snap() { (cd "$1" && find . \( -type f -o -type l \) | LC_ALL=C sort | while IFS= read -r f; do
  if [ -L "$f" ]; then echo "$f -> $(readlink "$f")"; else echo "$f $(cksum < "$f")"; fi; done); }

# Replace the placeholders in the files under $1 that hold text.
fill() { [ -s "$sedscript" ] || return 0
  grep -rlI '@\(REPO\|COMMIT\):' "$1" 2>/dev/null | while IFS= read -r f; do
    sed -f "$sedscript" "$f" > "$f.fill" && mv "$f.fill" "$f"; done; }

# Make the repositories of a case: repos/NAME/N-TAG/ is one commit, in the order of N.
build_repos() {
  local case=$1 work=$2 r v
  : > "$sedscript"
  for r in "$case"/repos/*/; do
    [ -d "$r" ] && echo "s|@REPO:$(basename "$r")@|file://$work/repos/$(basename "$r")|g" >> "$sedscript"
  done
  for r in "$case"/repos/*/; do
    [ -d "$r" ] || continue
    local name; name=$(basename "$r"); local repo=$work/repos/$name
    mkdir -p "$repo"; git -C "$repo" init -q
    git -C "$repo" config core.autocrlf false; git -C "$repo" config core.symlinks true
    for v in "$r"*/; do
      local base; base=$(basename "$v"); local tag=${base#*-}
      git -C "$repo" rm -rqf --ignore-unmatch . >/dev/null 2>&1
      find "$repo" -mindepth 1 -maxdepth 1 ! -name .git -exec rm -rf {} +
      cp -R "$v". "$repo"/
      # A fixture's .gitattributes would apply to this repository: it is stored as _gitattributes.
      find "$repo" -name _gitattributes -not -path '*/.git/*' | while IFS= read -r f; do mv "$f" "$(dirname "$f")/.gitattributes"; done
      fill "$repo"
      find "$repo" -depth -name '*@Q@*' -not -path '*/.git/*' | while IFS= read -r f; do mv "$f" "$(dirname "$f")/$(basename "$f" | sed 's/@Q@/?/g')"; done   # a ? cannot be in a name Windows checks out
      if [ -f "$r$base.links" ]; then
        while read -r path target; do mkdir -p "$repo/$(dirname "$path")"; ln -s "$target" "$repo/$path"; done < "$r$base.links"
      fi
      git -C "$repo" add -A -f
      if [ -f "$r$base.submodules" ]; then   # a path that is a submodule: a link to a commit this repository lacks
        while read -r path; do git -C "$repo" update-index --add --cacheinfo "160000,1111111111111111111111111111111111111111,$path"; done < "$r$base.submodules"
      fi
      git -C "$repo" commit -q --allow-empty -m "$base"
      local t
      for t in ${tag//+/ }; do   # a+b: two tags; a!: an annotated one; HEAD: none
        local name_only=${t%!}
        if [ "$name_only" != HEAD ]; then
          if [ "$t" != "$name_only" ]; then git -C "$repo" tag -a -m "$name_only" "$name_only"; else git -C "$repo" tag "$name_only"; fi
        fi
        echo "s|@COMMIT:$name:$name_only@|$(git -C "$repo" rev-parse HEAD)|g" >> "$sedscript"
      done
    done
  done
}

# Run the lines of a case's cmds. Prints why it failed, if it does.
run_cmds() {
  local case=$1 proj=$2 line before
  export CASE=$case REPOS=$work/repos
  while IFS= read -r line || [ -n "$line" ]; do
    case $line in ''|'#'*) continue ;; esac
    line=$(printf '%s\n' "$line" | sed -f "$sedscript")
    local verb=${line%% *} rest=${line#* }
    [ "$verb" = "$line" ] && rest=
    case $verb in
      run) (cd "$proj" && eval "\"\$client\" $rest") >"$work/out" 2>&1 || { echo "'$rest' failed: $(tail -n 3 "$work/out" | tr '\n' ' ')"; return 1; } ;;
      fail) before=$(snap "$proj")
        if (cd "$proj" && eval "\"\$client\" $rest") >"$work/out" 2>&1; then echo "'$rest' succeeded, but must be refused"; return 1; fi
        [ "$before" = "$(snap "$proj")" ] || { echo "'$rest' failed, but changed the project"; return 1; } ;;
      par) local a=${rest%% -- *} b=${rest#* -- }
        (cd "$proj" && eval "\"\$client\" $a") >"$work/out1" 2>&1 & local p1=$!
        (cd "$proj" && eval "\"\$client\" $b") >"$work/out2" 2>&1 & local p2=$!
        wait $p1; par1=$?; wait $p2; par2=$? ;;
      locked) # a client waits for another process's lock on the project, then does its work
        mkfifo "$work/release"; python3 "$here/hold.py" "$proj" < "$work/release" > "$work/held" & local holder=$!
        exec 7> "$work/release"
        local n=0; until grep -q held "$work/held" 2>/dev/null; do n=$((n+1)); [ $n -lt 100 ] || { echo "hold.py could not lock the project"; exec 7>&-; return 1; }; sleep 0.1; done
        before=$(snap "$proj")
        (cd "$proj" && eval "\"\$client\" $rest") >"$work/out" 2>&1 7>&- & local cp=$!   # not holding the pipe that releases the lock
        sleep 2
        if ! kill -0 $cp 2>/dev/null || [ "$before" != "$(snap "$proj")" ]; then echo "'$rest' did not wait for the lock on the project"; exec 7>&-; wait $holder; return 1; fi
        exec 7>&-; wait $holder
        wait $cp || { echo "'$rest' failed after the lock was released: $(tail -n 3 "$work/out" | tr '\n' ' ')"; return 1; } ;;
      sh) (cd "$proj" && eval "$rest") || { echo "setup '$rest' failed"; return 1; }
        fill "$proj" ;;   # a file the line copied in has its placeholders filled
      *) echo "bad line in cmds: $line"; return 1 ;;
    esac
  done < "$case/cmds"
}

# The files in expect/ must be in the project, byte for byte; and where expect/tlasm_modules/
# is there, the project's tlasm_modules/ holds those files and no other, but dot files.
check_expect() {
  local case=$1 proj=$2 exp=$work/expect f
  rm -rf "$exp"; [ -d "$case/expect" ] || return 0
  cp -R "$case/expect" "$exp"; fill "$exp"
  while IFS= read -r f; do
    f=${f#./}
    [ -e "$proj/$f" ] || { echo "missing $f"; return 1; }
    cmp -s "$exp/$f" "$proj/$f" || { echo "$f differs: $(diff "$exp/$f" "$proj/$f" | head -n 4 | tr '\n' ' ')"; return 1; }
  done < <(cd "$exp" && find . -type f)
  if [ -d "$exp/tlasm_modules" ]; then
    local want have
    want=$(cd "$exp/tlasm_modules" && find . -type f ! -name '.*' | LC_ALL=C sort)
    have=$(cd "$proj/tlasm_modules" 2>/dev/null && find . ! -type d ! -name '.*' | LC_ALL=C sort)
    [ "$want" = "$have" ] || { echo "tlasm_modules holds: $(echo $have), not: $(echo $want)"; return 1; }
  fi
  if [ -f "$case/absent" ]; then
    while IFS= read -r f; do [ -z "$f" ] || { [ ! -e "$proj/$f" ] && [ ! -L "$proj/$f" ] || { echo "$f must not be there"; return 1; }; }; done < "$case/absent"
  fi
}

for name in "${cases[@]}"; do
  case=$here/cases/$name
  skip=
  for need in $(cat "$case/needs" 2>/dev/null); do
    case $need in
      posix) [ $os = posix ] || skip=$need ;;
      nonroot) [ "$(id -u)" != 0 ] || skip=$need ;;
    esac
  done
  if [ -n "$skip" ]; then echo "skip $name (needs $skip)"; skipped=$((skipped+1)); continue; fi
  work=$(mktemp -d); sedscript=$work/sed; mkdir -p "$work/proj"
  build_repos "$case" "$work"
  [ -d "$case/project" ] && cp -R "$case/project/." "$work/proj/"
  fill "$work/proj"
  why=$(run_cmds "$case" "$work/proj") && why=$(check_expect "$case" "$work/proj")
  status=$?
  chmod -R u+w "$work" 2>/dev/null; rm -rf "$work"
  kf=$case/known; [ -f "$kf" ] || kf=$case/known.$(uname -s | tr 'A-Z' 'a-z')
  if [ -f "$kf" ]; then
    if [ $status -ne 0 ]; then echo "known $name ($(cat "$kf"))"; known=$((known+1))
    elif [ -f "$case/flaky" ]; then echo "known $name ($(cat "$kf"), passed this time)"; known=$((known+1))
    else echo "FAIL $name: passes, but is listed as known to fail ($(cat "$kf")): delete its known file"; failed=$((failed+1)); fi
  elif [ $status -eq 0 ]; then echo "pass $name"; passed=$((passed+1))
  else echo "FAIL $name: $why"; failed=$((failed+1)); fi
done
echo "$passed passed, $failed failed, $known known to fail, $skipped skipped"
[ $failed -eq 0 ]
