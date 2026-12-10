#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname -- "${BASH_SOURCE[0]}")/.."
root=$(pwd -P)
mode=native
flags=()
for arg in "$@"; do
  case "$arg" in
    --docker) mode=docker ;;
    --paranoid) flags+=(--paranoid) ;;
    *) echo "Usage: $0 [--docker] [--paranoid]" >&2; exit 2 ;;
  esac
done
if [[ $(lean --version) != *'commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc'* ]]; then
  echo 'Use the project-pinned Lean toolchain.' >&2
  exit 2
fi

if [[ $mode == docker ]]; then
  docker_cmd=(env -u DOCKER_HOST -u DOCKER_CONTEXT -u DOCKER_TLS -u DOCKER_TLS_VERIFY
    -u DOCKER_CERT_PATH docker --host=unix:///var/run/docker.sock)
  lean_root=$(lean --print-prefix)
  bwrap_bin=$(command -v bwrap)
  git_bin=$(command -v git)
  image=laguerre-paper-comparator:lean435
  cpus=${COMPARATOR_CPUS:-0-1}
  mkdir -p .lake
  "${docker_cmd[@]}" build --network none -t "$image" -f comparators/Dockerfile comparators
  runner=("${docker_cmd[@]}" run --rm --network none --user "$(id -u):$(id -g)"
    --cap-drop ALL --security-opt seccomp=unconfined --security-opt systempaths=unconfined
    --cpuset-cpus "$cpus"
    -v "$bwrap_bin:/usr/bin/bwrap:ro" -v "$git_bin:/usr/bin/git:ro"
    -v "$lean_root:$lean_root:ro" -v "$root:$root:ro" -v "$root/.lake:$root/.lake"
    -w "$root" -e "PATH=$lean_root/bin:/usr/bin:/bin" "$image")
else
  runner=()
fi

for config in comparators/PaperComparator/Generators/comparator.json comparators/PaperComparator/comparator.json; do
  printf 'Checking %s\n' "$config"
  "${runner[@]}" lake comparator --config "$config" "${flags[@]}"
done
