#!/bin/sh
set -eu
. .chrono-harness/ci/guide-commands.sh

# Only shell builtins and the injected command run in this test.
mock_instructions() {
    case "$calls" in
        0) test "$#" = 5 && test "$1" = init && test "$2" = --host-root &&
           test "$3" = 'empty host/default' && test "$4" = --locale && test "$5" = zh-CN || exit 91 ;;
        1) test "$#" = 3 && test "$1" = generate && test "$2" = --host-root &&
           test "$3" = 'empty host' || exit 92 ;;
        2) test "$#" = 3 && test "$1" = publish-rules && test "$2" = --locale &&
           test "$3" = zh-CN || exit 93 ;;
        *) exit 94 ;;
    esac
    calls=$((calls + 1))
    if test "$calls" = "$stop"; then return 17; fi
    printf '%s\n' "$1"
}

for stop in 1 2 3 4; do
    output=$(
        calls=0
        status=0
        render_guides mock_instructions 'empty host' || status=$?
        if test "$stop" = 4; then
            test "$calls" = 3 && test "$status" = 0 || exit 95
        else
            test "$calls" = "$stop" && test "$status" = 17 || exit 96
        fi
    )
    if test "$stop" = 4; then test "$output" = publish-rules
    else test -z "$output"
    fi
done
