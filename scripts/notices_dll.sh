#!/bin/sh
# Writes DIR/THIRD-PARTY-NOTICES for the DLLs in DIR, which ships with them:
# a DLL it knows no notice for fails. Run in Cygwin, whose own version the
# build machine's is.
# Usage: sh scripts/notices_dll.sh DIR
set -eu
dir=$1
out=$dir/THIRD-PARTY-NOTICES
echo "This program ships with the following third-party software." >"$out"
for dll in "$dir"/*.dll; do
  [ -e "$dll" ] || break
  case ${dll##*/} in
    cygwin1.dll)
      version=$(uname -r)
      version=${version%%-*}
      printf '\n== cygwin1.dll (Cygwin %s)\nSource: https://github.com/cygwin/cygwin/archive/refs/tags/cygwin-%s.tar.gz\n\n' \
        "$version" "$version" >>"$out"
      # the linking exception, then the LGPL and the GPL it adds to
      for text in CYGWIN_LICENSE COPYING.LIB COPYING; do
        curl -fsSL --retry 5 --retry-all-errors \
          "https://raw.githubusercontent.com/cygwin/cygwin/cygwin-$version/winsup/$text" >>"$out"
        echo >>"$out"
      done ;;
    *) echo "${dll##*/} ships, and scripts/notices_dll.sh knows no notice for it" >&2; exit 1 ;;
  esac
done
