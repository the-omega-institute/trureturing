# Bash 3 sets the script arguments after sourcing BASH_ENV.
emission_observe_verifier() {
    local command=$1
    shift
    [[ "${0##*/}" == lean-report-input.sh ]] || return 0
    if [[ -z "${emission_verifier_observed:-}" ]]; then
        [[ "${1:-}" == verify-scoped ]] || return 0
        printf '%s\n' "$@" >> "$EMISSION_VERIFY_CALLS"
        emission_verifier_observed=1
    fi
    case "$command" in
        "exec mise "*|"exec python3 "*)
            printf '%s\n' "$command" >> "$EMISSION_VERIFY_TRACE"
            ;;
    esac
}
trap 'emission_observe_verifier "$BASH_COMMAND" "$@"' DEBUG
