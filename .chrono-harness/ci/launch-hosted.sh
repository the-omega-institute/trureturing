#!/bin/sh
case "$(/usr/bin/uname -sm)" in
    'Linux x86_64') platform=linux-x86_64 digest=6e704a0f25ac767a26f1963e880ddfc2ea20e9f981ef1d64b8617bdca24475d3 ;;
    'Darwin arm64') platform=macos-aarch64 digest=c6c5b67aa7ac1fd62bc0c714cef19ae3a8bd02194274b74b1e51252abb83af67 ;;
    *) echo "Unsupported hosted platform" >&2; exit 1 ;;
esac
. .chrono-harness/installer/fetch.sh
run_release_tool host-bootstrap v0.2.0 "chrono-host-bootstrap-$platform" "$digest" "$@"
