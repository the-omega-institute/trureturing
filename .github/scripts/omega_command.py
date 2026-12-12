"""Launch pinned tools from the checkout after mise enters its pin directory."""

ENV_IN_DIRECTORY = (
    "/bin/sh", "-c", 'CDPATH= cd "$1" && shift && exec /usr/bin/env "$@"', "env-in-directory",
)
