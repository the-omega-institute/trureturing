from pathlib import Path
path = "tools/scripts/agent/seat/sshx-runner-lib.sh"
doc = "tools/scripts/agent/openproblem/README.md"

def select(code):
    original = '  local root="$1" newest\n'
    assert code.count(original) == 1
    selection = '''  local root="$1" newest seat_dir profile installed candidate
  seat_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P) || return 1
  profile="$seat_dir/../../../../Meta/research-seat-runner"
  if [ -z "${SSHX_PLUGIN_ROOT:-}" ] && [ -f "$profile/mise.toml" ]; then
    mise -C "$profile" install -q http:consensus-rnd-seat-runner >&2 || return 1
    installed=$(mise -C "$profile" where http:consensus-rnd-seat-runner) || return 1
    candidate="$installed/skills/sshx/scripts/run-codex-worker.sh"
    [ -f "$candidate" ] || return 1
    printf '%s\\n' "$candidate"
    return 0
  fi
'''
    return code.replace(original, selection).replace('  local candidate="$root/', '  candidate="$root/')

def guide(text):
    before = 'sshx 安装根由现有 `SSHX_PLUGIN_ROOT` 配置'
    after = '宿主在 `Meta/research-seat-runner/mise.toml` 固定 sshx runner 的发行源码和摘要；显式设置 `SSHX_PLUGIN_ROOT` 时使用该安装根'
    assert text.count(before) == 1
    return text.replace(before, after)
