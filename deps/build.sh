#!/bin/sh
# Builds the libraries manyan-cli.c links, statically, from pinned releases:
# zlib, OpenSSL, libssh2, curl and libarchive, and c-ares on Linux.
# libmanyan links none of them.
# Usage: sh deps/build.sh PREFIX [ARCH]   (ARCH: macOS's arm64 or x86_64)
#        sh deps/build.sh PREFIX cares    (c-ares alone, for manyan's own lookups)
# Writes PREFIX/link: the flags that link all of them, after -IPREFIX/include,
# and PREFIX/THIRD-PARTY-NOTICES, what a binary linking them ships.
# Needs a C compiler, make, perl, cmake and curl.
set -eu

ZLIB=1.3.2
OPENSSL=3.5.10   # LTS, supported to 2030-04-08
# libssh2 1.11.1, the last release, has CVEs that are fixed only on master
# (CVE-2026-55200 among them), so this is a commit of it.
LIBSSH2=8e93749dc25ebf3db627500078f1c735ac991b56
CURL=8.24.0
LIBARCHIVE=3.8.12
CARES=1.34.9
# Mozilla's roots, as curl.se extracts them: Windows' fallback (deps/tls.h).
# The newest is listed at https://curl.se/docs/caextract.html
CACERT=2026-12-03

prefix=$1
mkdir -p "$prefix/src" "$prefix/include" "$prefix/lib"
prefix=$(cd "$prefix" && pwd)
src=$prefix/src
jobs=$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)
# each library's build is quiet unless it fails
trap '[ $? = 0 ] || tail -n 60 "$(ls -t "$src"/*.log | head -n 1)" >&2' EXIT

fetch() { # name url sha256
  curl -fsSL --retry 5 --retry-all-errors -o "$src/$1.tar.gz" "$2"
  if command -v sha256sum >/dev/null; then got=$(sha256sum "$src/$1.tar.gz")
  else got=$(shasum -a 256 "$src/$1.tar.gz"); fi
  [ "${got%% *}" = "$3" ] || { echo "$1: sha256 ${got%% *}, pinned $3" >&2; exit 1; }
  rm -rf "${src:?}/$1" && mkdir "$src/$1"
  tar -xzf "$src/$1.tar.gz" -C "$src/$1" --strip-components=1
}

echo "This program includes the following third-party software." >"$prefix/THIRD-PARTY-NOTICES"
notice() { # name version source licence-file
  { printf '\n== %s %s\n%s\n\n' "$1" "$2" "$3"; cat "$4"; } >>"$prefix/THIRD-PARTY-NOTICES"
}

build_cares() {
  echo "== c-ares $CARES"
  fetch cares https://github.com/c-ares/c-ares/releases/download/v$CARES/c-ares-$CARES.tar.gz \
    9364b70a12eb59a06830fb488d9357f90100dff0d98b23ea3593a183d43e6f2f
  (cd "$src/cares" && ./configure --prefix="$prefix" --libdir="$prefix/lib" --disable-shared --enable-static \
      --disable-tests && make -j"$jobs" install) >"$src/cares.log" 2>&1
  notice c-ares $CARES https://github.com/c-ares/c-ares "$src/cares/LICENSE.md"
}

if [ "${2:-}" = cares ]; then
  build_cares
  exit
fi

fetch zlib https://github.com/madler/zlib/releases/download/v$ZLIB/zlib-$ZLIB.tar.gz \
  bb329a0a2cd0274d05519d61c667c062e06990d72e125ee2dfa8de64f0119d16
fetch openssl https://github.com/openssl/openssl/releases/download/openssl-$OPENSSL/openssl-$OPENSSL.tar.gz \
  809c73022dfbda5dc7c6c6908cb838d59cbbace61c02f4e6b5cbf0b3c456ca03
fetch libssh2 https://github.com/libssh2/libssh2/archive/$LIBSSH2.tar.gz \
  47afc2508d942ae091eb5f23a428cac322f587815561e32968859df2adce641b
fetch curl https://github.com/curl/curl/releases/download/curl-$(echo $CURL | tr . _)/curl-$CURL.tar.gz \
  879678355aba249bff88332d297dae28c606dbd435720faa52d166c2abf15ef4
fetch libarchive https://github.com/libarchive/libarchive/releases/download/v$LIBARCHIVE/libarchive-$LIBARCHIVE.tar.gz \
  6f7a14d9988277aa115ef9b6c83a4aaae8e0ff0aa5861ed1e743dbd81f4d7454

CFLAGS=-O2
host=          # configure's --host, when cross compiling
ssl_target=    # OpenSSL's, else it guesses
ssl_libs="-lssl -lcrypto"
system_libs=   # the operating system's own
curl_tls=
curl_cppflags=
curl_resolver=
cares_lib=
cmake_args=
case $(uname) in
  Darwin)
    arch=${2:-$(uname -m)}
    # a call to something newer than macOS 11 is an error, not a crash there
    CFLAGS="-O2 -arch $arch -mmacosx-version-min=11.0 -Werror=unguarded-availability-new"
    host=--host=$([ "$arch" = arm64 ] && echo aarch64 || echo x86_64)-apple-darwin
    ssl_target=darwin64-$arch-cc
    # Apple's SecTrust verifies certificates; curl has no Secure Transport.
    curl_tls=--with-apple-sectrust
    system_libs="-framework CoreFoundation -framework CoreServices -framework Security -framework SystemConfiguration" ;;
  CYGWIN*)
    ssl_target=Cygwin-x86_64
    # curl reads the Windows root store (CURLSSLOPT_NATIVE_CA) only when
    # _WIN32 is defined; Cygwin has the same API.
    curl_cppflags="-include $(cd "$(dirname "$0")" && pwd)/cygwin-wincrypt.h"
    system_libs="-lcrypt32 -lbcrypt -lxmllite -lole32 -luuid"  # xmllite: libarchive
    # not Windows' own gmake, further along the PATH, which cmake would
    # choose by its name and which knows no /cygdrive
    cmake_args=-DCMAKE_MAKE_PROGRAM=/usr/bin/make
    curl -fsSL --retry 5 --retry-all-errors -o "$prefix/cacert.pem" https://curl.se/ca/cacert-$CACERT.pem
    got=$(sha256sum "$prefix/cacert.pem")
    [ "${got%% *}" = e356a5219f234da64b8589947e3a6f1ed9fc0906358c8d354d804bf3c0ff2f12 ] ||
      { echo "cacert.pem: sha256 ${got%% *}, not the pinned one" >&2; exit 1; } ;;
  Linux)
    system_libs="-ldl -lpthread"
    # A static glibc's getaddrinfo loads the host's NSS modules, and crashes
    # on some (Fedora's, #1541): c-ares looks names up itself.
    curl_resolver=--enable-ares="$prefix"
    cares_lib="$prefix/lib/libcares.a" ;;
  *) echo "deps/build.sh: unknown system $(uname)" >&2; exit 1 ;;
esac
export CFLAGS
# nothing of the machine's: no Homebrew or distribution libraries
export PKG_CONFIG_LIBDIR="$prefix/lib/pkgconfig"

echo "== zlib $ZLIB"
(cd "$src/zlib" && ./configure --static --prefix="$prefix" && make -j"$jobs" install) >"$src/zlib.log" 2>&1

echo "== OpenSSL $OPENSSL"
(cd "$src/openssl" && ./Configure $ssl_target no-shared no-module no-tests no-docs \
    --prefix="$prefix" --libdir=lib --openssldir=/etc/ssl $([ "$(uname)" = Darwin ] && echo -mmacosx-version-min=11.0) &&
  make -j"$jobs" build_sw && make install_sw DESTDIR=) >"$src/openssl.log" 2>&1

echo "== libssh2 $LIBSSH2"
(cd "$src/libssh2" && cmake -S . -B build $cmake_args -DCMAKE_BUILD_TYPE=Release -DBUILD_SHARED_LIBS=OFF -DBUILD_STATIC_LIBS=ON \
    -DCRYPTO_BACKEND=OpenSSL -DOPENSSL_ROOT_DIR="$prefix" -DENABLE_ZLIB_COMPRESSION=OFF \
    -DBUILD_EXAMPLES=OFF -DBUILD_TESTING=OFF -DCMAKE_INSTALL_PREFIX="$prefix" -DCMAKE_INSTALL_LIBDIR=lib \
    $([ "$(uname)" = Darwin ] && echo -DCMAKE_OSX_ARCHITECTURES=${arch:-} -DCMAKE_OSX_DEPLOYMENT_TARGET=11.0) &&
  cmake --build build -j "$jobs" && cmake --install build) >"$src/libssh2.log" 2>&1

if [ -n "$curl_resolver" ]; then
  build_cares
fi

echo "== curl $CURL"
(cd "$src/curl" && ./configure $host --prefix="$prefix" --disable-shared --enable-static \
    --with-openssl="$prefix" --with-libssh2="$prefix" --with-zlib="$prefix" $curl_tls $curl_resolver \
    --without-ca-bundle --without-ca-path --without-libpsl --without-libidn2 --without-nghttp2 \
    --without-nghttp3 --without-ngtcp2 --without-quiche --without-brotli --without-zstd \
    --without-librtmp --disable-ldap --disable-ldaps --disable-manual --disable-docs \
    --disable-ftp --disable-telnet --disable-tftp --disable-pop3 --disable-imap --disable-smtp \
    --disable-gopher --disable-rtsp --disable-mqtt --disable-dict \
    LDFLAGS="-L$prefix/lib" LIBS="$ssl_libs -lz $system_libs" &&
  # configure's CPPFLAGS, which make's replace, and curl_cppflags
  make -j"$jobs" -C lib CPPFLAGS="$(sed -n 's/^CPPFLAGS = //p' lib/Makefile) $curl_cppflags" install &&
  make -C include install) >"$src/curl.log" 2>&1

echo "== libarchive $LIBARCHIVE"
(cd "$src/libarchive" && ./configure $host --prefix="$prefix" --disable-shared --enable-static \
    --with-zlib --without-openssl --without-nettle --without-mbedtls --without-xml2 --without-expat \
    --without-lzma --without-zstd --without-lz4 --without-bz2lib --without-libb2 --without-iconv \
    --disable-bsdtar --disable-bsdcpio --disable-bsdcat --disable-bsdunzip --disable-acl --disable-xattr \
    CPPFLAGS="-I$prefix/include" LDFLAGS="-L$prefix/lib" &&
  make -j"$jobs" install) >"$src/libarchive.log" 2>&1

echo "-DCURL_STATICLIB $prefix/lib/libarchive.a $prefix/lib/libcurl.a $cares_lib $prefix/lib/libssh2.a $prefix/lib/libssl.a $prefix/lib/libcrypto.a $prefix/lib/libz.a $system_libs" >"$prefix/link"

notice zlib $ZLIB https://github.com/madler/zlib "$src/zlib/LICENSE"
notice OpenSSL $OPENSSL https://github.com/openssl/openssl "$src/openssl/LICENSE.txt"
notice libssh2 $LIBSSH2 https://github.com/libssh2/libssh2 "$src/libssh2/COPYING"
notice curl $CURL https://github.com/curl/curl "$src/curl/COPYING"
notice libarchive $LIBARCHIVE https://github.com/libarchive/libarchive "$src/libarchive/COPYING"
if [ -f "$prefix/cacert.pem" ]; then
  echo "cacert.pem, beside this program, is Mozilla's root certificates as curl.se
extracts them, unmodified, under the Mozilla Public License 2.0
(https://www.mozilla.org/MPL/2.0/)." >"$src/cacert-licence"
  notice cacert.pem $CACERT https://curl.se/ca/cacert-$CACERT.pem "$src/cacert-licence"
fi
