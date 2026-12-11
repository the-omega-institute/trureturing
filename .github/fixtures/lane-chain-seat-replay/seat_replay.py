from pathlib import Path
import ast, json, os, sys, subprocess
area=Path(__file__).resolve().parent

def released(version):
    assert version=='58'
    return area/'upstream'

def select_profile(env,host,plugins):
    if os.environ['SEAT_REPLAY_ARCHIVE']=='fixed':
        profile=host/'Meta/research-seat-runner/mise.toml'
        profile.parent.mkdir(parents=True,exist_ok=True)
        profile.write_bytes((area/'runner.mise.toml').read_bytes())
        env.pop('SSHX_PLUGIN_ROOT',None)
        env['MISE_TRUSTED_CONFIG_PATHS']=str(host)
    else:
        env['SSHX_PLUGIN_ROOT']=str(plugins)

def verify_runner(log):
    paths=[line[7:] for line in log.splitlines() if line.startswith('RUNNER ')]
    assert len(paths)==1
    p=Path(paths[0]).resolve()
    import hashlib
    assert hashlib.sha256(p.read_bytes()).hexdigest()=='33a5584b065fe17a7b08639e125ffd867385624d8902452df3826c2e433f655a'
    if os.environ['SEAT_REPLAY_ARCHIVE']=='fixed':
        assert area/'upstream' not in p.parents and 'consensus-rnd-seat-runner' in str(p),p
    else:
        assert area/'upstream' in p.parents,p

def install(path, data, executable=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data.encode() if isinstance(data, str) else data)
    if executable:
        path.chmod(0o755)
def test_tools(tools, upstream_root=None):
    install(tools / "python3",
            "#!" + sys.executable + "\nimport os, sys\n"
            "if sys.argv[1:] == ['-c', 'import secrets;print(secrets.token_hex(12))'] and os.environ.get('SEAT_REPLAY_ID'):\n"
            "    print(os.environ['SEAT_REPLAY_ID'])\n"
            "else:\n    os.execv(sys.executable, [sys.executable, *sys.argv[1:]])\n", True)

    test_module = ast.parse(((upstream_root or released("58")) / "skills/sshx/tests/test_run_codex_worker.py").read_text())
    fixture, = [ast.literal_eval(n.value) for n in test_module.body if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "FAKE_CODEX" for t in n.targets)]
    install(tools / "carrier", fixture, True)
    install(tools / "codex", '''#!/bin/bash
if [ "$*" = "exec --skip-git-repo-check --sandbox read-only" ]; then cat >/dev/null; echo OK; exit 0; fi
exec "$(dirname "$0")/carrier" "$@"
''', True)
    # The initial host snapshot is deterministic. A second snapshot would exercise timing outside this provider.
    for name, body in {
        "top": "echo 'CPU usage: 1.00% user, 1.00% sys, 98.00% idle'",
        "pgrep": "exit 1",
        
        "ps": """if [ -n "${SEAT_REPLAY_ID:-}" ] && [ "$*" = "-axo pid=,ppid=,command=" ]; then
  echo "17 1 bash /other/run-codex-worker.sh --flight-id $SEAT_REPLAY_ID --work-target /some/other-tree"
else
  echo '17 1 /bin/bash'
fi""",
        "curl": '''case " $* " in *" application/json "*|*" content-type: application/json "*) printf '401';; *) exec /usr/bin/curl "$@";; esac''',
        "sleep": 'echo unexpected-sleep >&2; exit 88',
        "date": 'if [ "$*" = "-u +%FT%TZ" ]; then echo "2026-12-10T08:00:00Z"; else exec /bin/date "$@"; fi',
    }.items():
        install(tools / name, "#!/bin/bash\n" + body + "\n", True)
