#!/bin/sh
case "$(/usr/bin/uname -sm)" in
    'Linux x86_64') platform=linux-x86_64 digest=7a0435a903a83e0d0f9486a19f8044fdd40b885c2a87bc7917aaf5aa9d7dd25c ;;
    'Darwin arm64') platform=macos-aarch64 digest=65eb562e7d3c0dbbc21f0cf97637462fa8f9d24a4231fe569b26538027d91a63 ;;
    *) echo 'Unsupported installation platform.' >&2; exit 1 ;;
esac
entry=$(command -p realpath -- "$0") || exit $?
installer=${entry%/*}/installer
request=request.json
if [ -f "$installer/tools-only.json" ] && [ ! -e .chrono-harness/config.json ] && [ ! -L .chrono-harness/config.json ]; then
    request=tools-only.json
fi
. "$installer/fetch.sh"
CHRONO_PUBLIC_SH_ENTRY=$0 run_release_tool distribution v0.1.16-alpha.1 "chrono-distribution-$platform" "$digest" \
    install-mise --host-root . --request-root "$installer" --request "$request"
