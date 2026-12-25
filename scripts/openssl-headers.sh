#!/usr/bin/env bash
# Install the OpenSSL headers that match the OpenSSL the Lean toolchain links.
#
# kleis links the static libssl.a/libcrypto.a shipped inside the Lean toolchain (lake passes
# `-lssl -lcrypto` and leanc finds them there), but the toolchain ships no headers. Compiling
# ffi/Tls.c against whatever libssl-dev the distribution has would mean compiling against one
# OpenSSL and linking another. This fetches the release the toolchain bundles, checks it against
# a pinned SHA-256, generates its public headers, and installs them where lakefile.lean looks:
#
#   .lake/openssl/include/openssl/*.h
#
# Usage: scripts/openssl-headers.sh [destination]   (default: .lake/openssl under the repository)
#
# Needs perl, make and a C compiler (OpenSSL's Configure probes for one). Set OPENSSL_TARBALL to
# a downloaded openssl-<version>.tar.gz to skip the download; it is checked against the same sum.
#
# On a toolchain bump that moves the bundled OpenSSL, this refuses to run until OPENSSL_VERSION
# and OPENSSL_SHA256 below are changed to match (the release page lists the sum).
set -euo pipefail

OPENSSL_VERSION=4.1.1
OPENSSL_SHA256=cb6a1080edd2f71fd0cf785d57df479fe67998aa166151f407cb50e50db8fc62

root="$(cd "$(dirname "$0")/.." && pwd)"
dest="${1:-$root/.lake/openssl}"

# The version the toolchain links, read from the version string compiled into the library.
prefix="$(cd "$root" && lean --print-prefix)"
lib="$prefix/lib/libcrypto.a"
if [ ! -f "$lib" ]; then
  echo "openssl-headers: $lib not found; does this toolchain still bundle OpenSSL?" >&2
  exit 1
fi
linked="$(grep -aoE 'OpenSSL [0-9]+\.[0-9]+\.[0-9]+' "$lib" | head -n1 | cut -d' ' -f2)"
if [ "$linked" != "$OPENSSL_VERSION" ]; then
  echo "openssl-headers: the toolchain links OpenSSL ${linked:-(unknown)}, this script pins" \
       "$OPENSSL_VERSION; update OPENSSL_VERSION and OPENSSL_SHA256 in $0" >&2
  exit 1
fi

if [ -f "$dest/include/openssl/opensslv.h" ] \
   && grep -q "OPENSSL_FULL_VERSION_STR \"$OPENSSL_VERSION\"" "$dest/include/openssl/opensslv.h"; then
  echo "openssl-headers: OpenSSL $OPENSSL_VERSION headers already in $dest/include"
  exit 0
fi

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
tarball="${OPENSSL_TARBALL:-}"
if [ -z "$tarball" ]; then
  tarball="$work/openssl-$OPENSSL_VERSION.tar.gz"
  curl -sSfL -o "$tarball" \
    "https://github.com/openssl/openssl/releases/download/openssl-$OPENSSL_VERSION/openssl-$OPENSSL_VERSION.tar.gz"
fi
echo "$OPENSSL_SHA256  $tarball" | sha256sum -c - >/dev/null
tar -xzf "$tarball" -C "$work"
cd "$work/openssl-$OPENSSL_VERSION"
# Only the configuration, which is what the generated headers (configuration.h above all,
# with the target's word sizes) depend on; nothing is compiled.
perl Configure no-docs >/dev/null
make build_generated >/dev/null

rm -rf "$dest/include"
mkdir -p "$dest/include"
cp -R include/openssl "$dest/include/"
echo "openssl-headers: installed OpenSSL $OPENSSL_VERSION headers in $dest/include"
