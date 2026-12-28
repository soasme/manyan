#!/bin/sh
# The THIRD-PARTY-NOTICES of a release executable, on stdout, checked against
# what the linker put into it: a library linked and not noticed fails.
# Usage: sh scripts/notices.sh MAP NOTICES
#   MAP      the executable's link map (-Wl,-Map=MAP; macOS: -Wl,-map,MAP)
#   NOTICES  deps/build.sh's, for the libraries it built
# A statically linked glibc needs a Debian or Ubuntu build machine, for its
# licence.
set -eu
map=$1
all=$(mktemp)
trap 'rm -f "$all"' EXIT
cat "$2" >"$all"

# the archives a member of which is in the executable: lib.a(member.o), or
# in newer macOS maps lib.a[2](member.o)
linked=$(grep -o '[^ ()]*\.a[([]' "$map" | sed 's|.$||' | sort -u)
[ -n "$linked" ] || { echo "$map: no archive member; not a link map?" >&2; exit 1; }

# the command calls these (CLI_DEPS): without them it fell back to running
# curl and tar
for lib in libcurl.a libarchive.a; do
  case $linked in
    */$lib*) ;;
    *) echo "$map: $lib is not linked in" >&2; exit 1 ;;
  esac
done

# Cygwin's libm.a and the like are names of its own library, not glibc's
system=$(uname)
case $system in CYGWIN*) glibc= ;; *) glibc=glibc ;; esac

case $glibc:$linked in
  glibc:*/libc.a*)
    {
      printf '\n== glibc %s\nhttps://sourceware.org/git/glibc.git\n\n' "$(dpkg-query -W -f='${Version}' libc6-dev)"
      echo "Linked statically. This program's own source, to link it with another glibc,"
      echo "is at https://github.com/soasme/manyan."
      echo
      cat /usr/share/doc/libc6/copyright /usr/share/common-licenses/LGPL-2.1
    } >>"$all" ;;
esac

missing=0
for path in $linked; do
  # Windows' own import libraries, as MinGW-w64 makes them for Cygwin
  case $path in */w32api/*) continue ;; esac
  archive=${path##*/}
  case $archive in
    libc.a | libm.a | libm-[0-9]*.a | libmvec.a | libpthread.a | libdl.a | librt.a)
      [ -n "$glibc" ] || continue # cygwin1.dll's
      name=glibc ;;
    # GPL with the runtime library exception: no notice owed
    libgcc.a | libgcc_eh.a) continue ;;
    # cygwin1.dll's, noticed with it (notices_dll.sh)
    libcygwin.a) continue ;;
    # the compiler's runtime on macOS: LLVM's exception asks no notice
    libclang_rt.*.a) continue ;;
    libcares.a) name=c-ares ;;
    libz.a) name=zlib ;;
    libssl.a | libcrypto.a) name=OpenSSL ;;
    libcurl.a) name=curl ;;
    libarchive.a) name=libarchive ;;
    *) echo "$archive is linked in, and scripts/notices.sh knows no notice for it" >&2
       missing=1
       continue ;;
  esac
  grep -q "^== $name " "$all" || { echo "$archive is linked in, and THIRD-PARTY-NOTICES lacks $name" >&2; missing=1; }
done
[ $missing = 0 ] && cat "$all"
