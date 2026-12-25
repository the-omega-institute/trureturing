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
    IFS= read -r input && test "$input" = "request $calls" || exit 95
    printf '%s\n' "$calls" >&2
    if test "$calls" = "$stop"; then return "$failure"; fi
    printf '%s\n' "$1"
}

# Keep the diagnostic stream separate from the published JSON channel.
for stop in 1 2 3 4; do
    for failure in 1 17; do
        diagnostics=$(
            exec 3>&1
            output=$(
                calls=0
                status=0
                render_guides mock_instructions 'empty host' 2>&3 <<'INPUT' || status=$?
request 1
request 2
request 3
INPUT
                if test "$stop" = 4; then
                    test "$calls" = 3 && test "$status" = 0 || exit 96
                else
                    test "$calls" = "$stop" && test "$status" = "$failure" || exit 97
                fi
            ) || exit $?
            if test "$stop" = 4; then test "$output" = publish-rules
            else test -z "$output"
            fi
        )
        case "$stop" in
            1) test "$diagnostics" = 1 ;;
            2) test "$diagnostics" = '1
2' ;;
            *) test "$diagnostics" = '1
2
3' ;;
        esac
    done
done
