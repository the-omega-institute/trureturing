"""Substitute the retry document producer in the installed recovery command."""
import re
entry="tools/scripts/agent/openproblem/op-resume-seat.sh"
def select(source, *, withdraw=False):
    a=source.index('if [ "$ATT" -gt 1 ]; then\n')+len('if [ "$ATT" -gt 1 ]; then\n')
    b=source.index('else\n  cp "$BRIEF" "$OUT"',a)
    legacy=source[a:b]
    assert legacy.count('> RESUME NOTE')==1 and '    cat "$BRIEF"' in legacy
    profile='''  __OP_REPO=$(cd "$__OP_SEAT_DIR/../../../.." && pwd -P)
  if [ -f "$__OP_REPO/Meta/seat-recovery-brief/mise.toml" ]; then
    mise -C "$__OP_REPO/Meta/seat-recovery-brief" exec http:trureturing-scribe-seat-recovery -- \\
      trureturing-scribe seat-recovery-brief "$BRIEF" "$(date -u +%FT%TZ)" "$ATT" "$FLIGHT" "$WT" > "$OUT" || {
        echo "RESUME_FAIL recovery-brief $OUT"; exit 3; }
'''
    if withdraw:
        profile+='''  else
    echo "RESUME_FAIL recovery-brief profile"; exit 3
  fi
'''
    else:
        profile+='  else\n'+''.join('  '+s for s in legacy.splitlines(keepends=True))+'  fi\n'
    return source[:a]+profile+source[b:]
