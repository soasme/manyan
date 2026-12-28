#!/bin/sh
# The THIRD-PARTY-NOTICES of a statically linked Linux executable, on
# stdout, checked against what the linker put into it: a library linked and
# not noticed fails.
# Usage: sh scripts/notices.sh MAP NOTICES
#   MAP      the executable's link map (-Wl,-Map=MAP)
#   NOTICES  deps/build.sh's, for the libraries it built
# Needs a Debian or Ubuntu build machine, for glibc's licence.
set -eu
map=$1
all=$(mktemp)
trap 'rm -f "$all"' EXIT
cat "$2" >"$all"

# the archives a member of which is in the executable
linked=$(grep -o '[^ ()]*\.a(' "$map" | sed 's|.*/||; s|($||' | sort -u)
[ -n "$linked" ] || { echo "$map: no archive member; not a link map?" >&2; exit 1; }

case $linked in
  *libc.a*)
    {
      printf '\n== glibc %s\nhttps://sourceware.org/git/glibc.git\n\n' "$(dpkg-query -W -f='${Version}' libc6-dev)"
      echo "Linked statically. This program's own source, to link it with another glibc,"
      echo "is at https://github.com/soasme/manyan."
      echo
      cat /usr/share/doc/libc6/copyright /usr/share/common-licenses/LGPL-2.1
    } >>"$all" ;;
esac

missing=0
for archive in $linked; do
  case $archive in
    libc.a | libm.a | libm-[0-9]*.a | libmvec.a | libpthread.a | libdl.a | librt.a) name=glibc ;;
    # GPL with the runtime library exception: no notice owed
    libgcc.a | libgcc_eh.a) continue ;;
    libcares.a) name=c-ares ;;
    libz.a) name=zlib ;;
    libssl.a | libcrypto.a) name=OpenSSL ;;
    libssh2.a) name=libssh2 ;;
    libcurl.a) name=curl ;;
    libarchive.a) name=libarchive ;;
    *) echo "$archive is linked in, and scripts/notices.sh knows no notice for it" >&2
       missing=1
       continue ;;
  esac
  grep -q "^== $name " "$all" || { echo "$archive is linked in, and THIRD-PARTY-NOTICES lacks $name" >&2; missing=1; }
done
[ $missing = 0 ] && cat "$all"
