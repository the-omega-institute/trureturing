entry='tools/scripts/agent/seat/dispatch.sh'
def select(source,*,withdraw=False):
 start=source.index('RUNROOT="${TMPDIR:-/tmp}/consensus-rnd/sshx"')
 end=source.index('echo "FLIGHT $FLIGHT attempt=$ATT"',start)
 old=source[start:end]
 assert 'no-free-attempt' in old
 replace='''SELECTOR_PROFILE="$SEAT_DIR/../../../../Meta/research-seat-attempt"
if [ -z "${SSHX_PLUGIN_ROOT:-}" ] && [ -f "$SELECTOR_PROFILE/mise.toml" ]; then
  ATT=$(mise -C "$SELECTOR_PROFILE" exec http:trureturing-seat-attempt -- \\
    trureturing-seat-attempt "$RUNNER" "$FLIGHT" "$ATT") || {
    [ -z "$ATT" ] || printf '%s\\n' "$ATT"
    exit 3
  }
else
'''+('  echo "DISPATCH_FAIL attempt selector profile"; exit 3\n' if withdraw else ''.join('  '+line for line in old.splitlines(keepends=True)))+'fi\n'
 return source[:start]+replace+source[end:]
