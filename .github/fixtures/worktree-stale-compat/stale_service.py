"""Exercise both legacy stale Make aliases on the actual aggregate-free host commit."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import uuid


def exercise(invoke, out):
    root = Path.cwd().resolve()
    absent = ('Meta/tools-release.json', 'tools', 'build/tools-releases')
    def aggregate_free(path):
        assert not any((path / name).exists() for name in absent), path

    def git(path, *args):
        return subprocess.check_output(['git', '-C', str(path), *map(str, args)], text=True).strip()

    aggregate_free(root)
    revision = git(root, 'rev-parse', 'HEAD')
    tree = git(root, 'rev-parse', 'HEAD^{tree}')
    branch = 'stale-probe/' + uuid.uuid4().hex
    marker = 'branch.' + branch + '.worktreeStaleHead'
    records = {}
    with tempfile.TemporaryDirectory(prefix='stale-make-', dir=os.environ['RUNNER_TEMP']) as folder:
        linked = Path(folder).resolve() / 'linked tree'
        detached = Path(folder).resolve() / 'detached tree'
        paths = []
        main_branch = None
        def make(label, cwd, target, path=None, expected_error=None):
            trust = os.environ.get('MISE_TRUSTED_CONFIG_PATHS', '')
            args = ['env', 'MISE_TRUSTED_CONFIG_PATHS='+os.pathsep.join(filter(None, (trust, str(linked), str(root)))),
                    'make', '--no-print-directory', '-C', str(cwd), target, 'WORKTREE_PROTOCOL=legacy']
            if path is not None:
                args.append('WORKTREE_PATH='+str(path))
            row = invoke('worktree-stale-'+label, args)
            assert not row['timed_out'] and not row.get('aggregate_indicators')
            raw = (out/('worktree-stale-'+label+'.log')).read_text()
            entries = [json.loads(line) for line in raw.splitlines() if line.startswith('{')]
            if expected_error:
                assert row['exit'] == 2, (label, row['exit'], raw[-800:])
                record, = [r for r in entries if r.get('operation') == 'mark-stale' and r.get('status') == 'failed']
                assert record['error'] == expected_error, record['error']
                records[label] = {'entry': target, 'exit': 2, 'error': record['error']}
            else:
                assert row['exit'] == 0, (label, row['exit'], raw[-800:])
                record, = [r for r in entries if r.get('event') == 'worktree_stale']
                assert record['status'] == 'stale' and record['branch'] == branch
                assert Path(record['path']).resolve() == linked
                assert record['head'] == git(linked, 'rev-parse', 'HEAD') == git(root, 'config', '--get', marker)
                records[label] = {'entry': target, 'exit': 0, 'head': record['head'], 'branch': branch, 'event': record['event']}
        try:
            git(root, 'worktree', 'add', '--no-checkout', '-b', branch, linked, revision)
            paths.append(linked)
            git(linked, 'sparse-checkout', 'set', '--no-cone', '/Makefile', '/.chrono-harness/worktree.json',
                '/.config/mise/conf.d/chrono-worktree.toml', '/Meta/worktree-stale/source/mise.toml')
            git(linked, 'reset', '--hard', revision)
            assert git(linked, 'rev-parse', 'HEAD^{tree}') == tree
            git(root, 'worktree', 'add', '--no-checkout', '--detach', detached, revision)
            paths.append(detached)
            dirty = linked/'retained untracked file'
            dirty.write_bytes(b'preserve locally edited contents\n')
            make('linked-default-path', linked, 'worktree-stale')
            git(linked, '-c', 'user.name=Worktree acceptance', '-c', 'user.email=worktree@invalid',
                '-c','commit.gpgsign=false', 'commit', '--allow-empty', '-m', 'Advance the temporary worktree after marking it')
            advanced = git(linked, 'rev-parse', 'HEAD')
            assert advanced != revision and git(root, 'config', '--get', marker) == revision
            make('linked-explicit-path', root, 'worktree-return', linked)
            # actions/checkout selects a detached SHA. Attach the same commit for the main-worktree refusal.
            if not git(root, 'branch', '--show-current'):
                name = branch+'-main'
                git(root, 'switch', '-c', name, revision)
                main_branch = name
            make('main-refusal', root, 'worktree-return', root, 'main worktree cannot be returned')
            make('detached-refusal', root, 'worktree-stale', detached, 'worktree registration or attachment changed')
            assert git(root, 'config', '--get', marker) == advanced and dirty.read_bytes() == b'preserve locally edited contents\n'
            aggregate_free(root)
            aggregate_free(linked)
        finally:
            if main_branch is not None:
                git(root, 'switch', '--detach', revision)
                git(root, 'branch', '-D', main_branch)
            for path in reversed(paths):
                git(root, 'worktree', 'remove', '--force', path)
            if linked in paths:
                git(root, 'branch', '-D', branch)
    return {'revision': revision, 'tree': tree, 'protocol': 'legacy', 'advanced_head': advanced, 'calls': records}
