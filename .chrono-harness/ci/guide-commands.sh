# Render the pinned default and the host in separate empty targets.
# Reserve stdout for the feed consumed by the registration check.
render_guides() {
    "$1" init --host-root "$2/default" --locale zh-CN >/dev/null || return $?
    "$1" generate --host-root "$2" >/dev/null || return $?
    "$1" publish-rules --locale zh-CN
}
