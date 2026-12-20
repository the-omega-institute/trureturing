#!/bin/sh
# Select the executable from the host OS. The Rust program observes the caller's PATH.
case "$(/usr/bin/uname -sm)" in
    'Linux x86_64') platform=linux-x86_64 digest=c75c013b449523f62e020a17f6955703a9140581c5d56080d6210324679033d8 ;;
    'Darwin arm64') platform=macos-aarch64 digest=ed6c45cead3fa520d7a5f8866726dcf0805ea11a1d4ddccd2e27decae28aaccd ;;
    *) echo "Unsupported hosted platform" >&2; exit 1 ;;
esac
. .chrono-harness/installer/fetch.sh
run_release_tool host-bootstrap v0.1.31 "chrono-host-bootstrap-$platform" "$digest" "$@"
