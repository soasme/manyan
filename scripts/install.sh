#!/bin/sh
# Install manyan: curl -fsSL https://manyan.julin.ai/install.sh | sh
# MANYAN_VERSION=0.36.17 pins a version; MANYAN_INSTALL_DIR sets the target
# (default ~/.local/bin). The archive is checked against the release's
# SHA256SUMS. The body is a function called on the last line, so a
# truncated download runs nothing.
set -eu

install_manyan() {
  repo=https://github.com/soasme/manyan/releases
  case "$(uname -s)" in
    Linux) os=linux ;;
    Darwin) os=macos ;;
    *) echo "install.sh: Linux and macOS only; on Windows take the .zip from $repo" >&2; exit 1 ;;
  esac
  case "$(uname -m)" in
    x86_64 | amd64) arch=x86_64 ;;
    arm64 | aarch64) arch=arm64 ;;
    *) echo "install.sh: no build for $(uname -m)" >&2; exit 1 ;;
  esac
  version=${MANYAN_VERSION:-}
  if [ -z "$version" ]; then
    url=$(curl -fsSL -o /dev/null -w '%{url_effective}' "$repo/latest")
    version=${url##*/v}
  fi
  version=${version#v}
  name=manyan-$version-$os-$arch
  dir=${MANYAN_INSTALL_DIR:-$HOME/.local/bin}
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT

  curl -fsSL -o "$tmp/$name.tar.gz" "$repo/download/v$version/$name.tar.gz"
  curl -fsSL -o "$tmp/SHA256SUMS" "$repo/download/v$version/SHA256SUMS"
  want=$(awk -v f="$name.tar.gz" '$2 == f { print $1 }' "$tmp/SHA256SUMS")
  if command -v sha256sum >/dev/null 2>&1; then
    got=$(sha256sum "$tmp/$name.tar.gz" | awk '{ print $1 }')
  else
    got=$(shasum -a 256 "$tmp/$name.tar.gz" | awk '{ print $1 }')
  fi
  if [ -z "$want" ] || [ "$want" != "$got" ]; then
    echo "install.sh: checksum mismatch for $name.tar.gz; nothing installed" >&2
    exit 1
  fi

  tar -xzf "$tmp/$name.tar.gz" -C "$tmp"
  mkdir -p "$dir"
  cp "$tmp/$name/manyan" "$dir/manyan.new"
  chmod 755 "$dir/manyan.new"
  mv "$dir/manyan.new" "$dir/manyan"
  echo "Installed manyan $version to $dir/manyan"
  case ":$PATH:" in
    *":$dir:"*) ;;
    *) echo "$dir is not on your PATH" ;;
  esac
}

install_manyan
