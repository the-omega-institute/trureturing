# BASH_ENV hook. Record real verifier entry and route without replacing a consumer.
if [[ "${0##*/}" == lean-report-input.sh && "${1:-}" == verify-scoped ]]; then
    printf '%s\n' "$@" >> "$EMISSION_VERIFY_CALLS"
    exec 19>>"$EMISSION_VERIFY_TRACE"
    BASH_XTRACEFD=19
    set -x
fi
