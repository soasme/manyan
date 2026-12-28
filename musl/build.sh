#!/bin/sh
# Inside Alpine, the checkout at /io: manyan against musl, fully static, as
# the release links it (LDFLAGS=-static, profile-guided), with musl's malloc and
# with mimalloc; then #1549's libraries and their tests. Binaries and logs go to
# /io/out.
set -u
apk add --no-cache build-base python3 linux-headers perl cmake curl bash >/dev/null || exit 1
gcc --version | head -1 > /io/out/musl-gcc.txt
cp -r /io /src && rm -rf /src/.obj /src/out && cd /src || exit 1

build() { # name, linker flags
  rm -rf manyan .obj
  make LDFLAGS="$2" > /io/out/build-$1.log 2>&1
  echo "build $1: exit $?" | tee -a /io/out/results.txt
  cp manyan /io/out/manyan-$1
}
build musl -static

curl -sSfL -o /tmp/mi.tar.gz https://github.com/microsoft/mimalloc/archive/refs/tags/v2.2.4.tar.gz &&
  echo "754a98de5e2912fddbeaf24830f982b4540992f1bab4a0a8796ee118e0752bda  /tmp/mi.tar.gz" | sha256sum -c - >/dev/null &&
  tar -xzf /tmp/mi.tar.gz -C /tmp &&
  gcc -O2 -DNDEBUG -DMI_MALLOC_OVERRIDE -fno-builtin-malloc -I/tmp/mimalloc-2.2.4/include -c /tmp/mimalloc-2.2.4/src/static.c -o /tmp/mimalloc.o ||
  exit 1
build mimalloc "-static /tmp/mimalloc.o"

# the libraries manyan-cli.c is to link (#1549), against musl
if sh deps/build.sh /tmp/deps > /io/out/deps.log 2>&1 &&
   cc -O2 -static -I/tmp/deps/include deps/link_test.c $(cat /tmp/deps/link) -o /tmp/link_test >> /io/out/deps.log 2>&1; then
  { /tmp/link_test && python3 deps/tls_test.py certs /tmp/deps/bin/openssl /tmp/deps/certs &&
    python3 deps/tls_test.py run /tmp/deps/certs /tmp/link_test && python3 deps/unpack_test.py /tmp/link_test; } >> /io/out/deps.log 2>&1
  echo "deps tests: exit $?" >> /io/out/results.txt
  cp /tmp/link_test /io/out/link_test-musl
else
  echo "deps build: failed" >> /io/out/results.txt
fi
