# The kleis daemon, as a container: `kleisd` by default, with `kleis` beside it for the
# administrative commands (`docker exec kleis kleis token list`, and so on).
#
# Build context is the repository root:  docker build -f docker/Dockerfile .

# ---- Build ----
# No official Lean image: elan installs exactly the toolchain lean-toolchain pins, as `lake`
# would locally.
FROM debian:bookworm-slim@sha256:8fc23199a66929a35c183c2592c022cd5a99f07fd512fc0e1b9cee4b7329fe2c AS build
# `build-essential` for the `cc` that compiles the C shims under ffi/, and the `make` and
# `perl` that generate the OpenSSL headers below. No `libssl-dev`: its headers are not those of
# the OpenSSL the binaries link.
RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates curl git build-essential \
    && rm -rf /var/lib/apt/lists/*
ENV ELAN_HOME=/root/.elan
ENV PATH="${ELAN_HOME}/bin:${PATH}"
# A pinned release tarball whose SHA-256 is checked here, not the elan-init.sh on master piped
# into a shell: whatever that URL serves tomorrow is not what was reviewed today. To bump,
# change ELAN_VERSION and both sums (the release page lists them next to each asset).
ARG ELAN_VERSION=v4.5.0
ARG ELAN_SHA256_X86_64=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4
ARG ELAN_SHA256_AARCH64=bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695
RUN set -eu; \
    arch="$(uname -m)"; \
    case "$arch" in \
      x86_64)  sha="$ELAN_SHA256_X86_64" ;; \
      aarch64) sha="$ELAN_SHA256_AARCH64" ;; \
      *) echo "unsupported architecture: $arch" >&2; exit 1 ;; \
    esac; \
    asset="elan-${arch}-unknown-linux-gnu.tar.gz"; \
    mkdir /tmp/elan && cd /tmp/elan; \
    curl -sSfL -o "$asset" "https://github.com/leanprover/elan/releases/download/${ELAN_VERSION}/${asset}"; \
    echo "${sha}  ${asset}" | sha256sum -c -; \
    tar -xzf "$asset"; \
    ./elan-init -y --no-modify-path --default-toolchain none; \
    cd /; rm -rf /tmp/elan
WORKDIR /src
# The headers of the OpenSSL release the toolchain bundles, at the SHA-256 the script pins, into
# .lake/openssl/include where lakefile.lean looks: the binaries link the toolchain's static
# OpenSSL (4.1.1 with Lean v4.37.1), which ships without headers. Its own layer, rebuilt only
# when the toolchain or the pin changes.
COPY lean-toolchain ./
COPY scripts/openssl-headers.sh ./scripts/
RUN scripts/openssl-headers.sh
COPY lakefile.lean lake-manifest.json ./
COPY Kleis.lean Kleisd.lean Main.lean ./
COPY Kleis ./Kleis
COPY ffi ./ffi
# The two executables, not the default target: the test driver has no place in the image.
# They link the Lean toolchain's own static OpenSSL, so OpenSSL fixes reach the image with a
# toolchain bump rather than from apt.
RUN lake build kleis kleisd

# ---- Runtime ----
FROM debian:bookworm-slim@sha256:8fc23199a66929a35c183c2592c022cd5a99f07fd512fc0e1b9cee4b7329fe2c AS runtime
# `ca-certificates` is the trust store origins are verified against (kleisd refuses to start
# with an empty one); `curl` is for the health check.  No libssl: the binaries carry their own.
RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates curl \
    && rm -rf /var/lib/apt/lists/*
COPY --from=build /src/.lake/build/bin/kleisd /src/.lake/build/bin/kleis /usr/local/bin/
# The extensions a deployment enables by name (`extensions = [...]` in config.toml); one under
# /kleis/config/extensions/<name> takes precedence, for a deployment that needs its own.
COPY extensions /usr/share/kleis/extensions

# Configuration under /kleis/config, state under /kleis/data: a deployment mounts the first
# read-only and the second as a volume that outlives the container.
ENV KLEIS_HOME=/kleis
# An unprivileged account with a fixed uid, so a deployment can own the state directory to it.
RUN useradd --system --uid 990 --home-dir /kleis --no-create-home kleis \
    && mkdir -p /kleis/config /kleis/data && chown kleis /kleis/data
USER kleis

EXPOSE 8080
VOLUME ["/kleis/data"]

# Any valid response means the daemon is up: without a token it answers 407.
HEALTHCHECK --interval=30s --timeout=3s --start-period=5s \
  CMD curl -s -o /dev/null http://127.0.0.1:8080/ || exit 1

ENTRYPOINT ["kleisd"]
