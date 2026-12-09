"""Exercise the contributor's maintenance Make targets on the selected retirement checkout."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import tempfile
import tomllib


def exercise(invoke, out, *, observe_previous=False):
    assert os.environ['RUNNER_ENVIRONMENT']=='github-hosted'
    mac = platform.system() == 'Darwin'
    manager = 'launchctl' if mac else 'systemctl'
    queue = Path('.git/worktree-maintenance')
    assert not queue.exists()
    assert not Path('Meta/tools-release.json').exists()
    originals = os.environ['PATH']
    with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as folder:
        fixture = Path(folder)
        stub = fixture / manager
        stub.write_text('#!/bin/sh\nprintf "%s\\n" "$*" >> "$0.calls"\n')
        stub.chmod(0o755)
        os.environ['PATH'] = str(fixture) + os.pathsep + originals
        assert shutil.which(manager) == str(stub)

        def call(label, target, legacy=False):
            args = ['make', 'worktree-maintenance-'+target]
            if legacy:
                args.append('WORKTREE_CLEANUP=legacy')
            row = invoke(label, args)
            if row['exit'] or row['timed_out']:
                raise ValueError(f'{label} exited {row["exit"]}')
            lines = (out/(label+'.log')).read_text().splitlines()
            return json.loads(lines[-1])

        try:
            assert call('initial-status','status') == {'service':None,'last_run':None,'pending':0}
            assert call('notify','notify') == {'service_installed':False,'status':'queued'}
            with (queue/'lock').open('a') as lease:
                fcntl.flock(lease,fcntl.LOCK_EX|fcntl.LOCK_NB)
                busy = call('busy','run')
                assert (busy['status'],busy['requests_consumed']) == ('busy',0)
            finished = call('drain','run')
            assert (finished['status'],finished['requests_consumed']) == ('succeeded',1)
            installed = call('install','install')
            refresh = call('refresh','install')
            for record in (installed,refresh):
                assert record['provider']=='chrono-worktree' and record['notification']=={'status':'queued','service_installed':True}
            pin = tomllib.loads(Path('.config/mise/conf.d/chrono-worktree.toml').read_text())['tools']['http:chrono-worktree']
            expected = pin['platforms']['macos-arm64' if mac else 'linux-x64']['checksum'].removeprefix('sha256:')
            with (queue/'runtime'/('chrono-worktree-'+expected)).open('rb') as worker:
                assert hashlib.file_digest(worker,'sha256').hexdigest()==expected
            status = call('installed-status','status')
            assert status['pending']==2 and status['service']['provider']=='chrono-worktree'
            assert call('uninstall','uninstall')=={'status':'uninstalled'}
            final = call('after-uninstall','status')
            assert final['pending']==2 and final['service'] is None and final['last_run']==status['last_run']
            if observe_previous:
                missing = {}
                for target in ('run','install'):
                    label = 'legacy-'+target
                    row = invoke(label, ['make','worktree-maintenance-'+target,'WORKTREE_CLEANUP=legacy'])
                    log = (out/(label+'.log')).read_text()
                    assert row['exit']==2 and ('Meta/tools-release.json' in log or 'No such file or directory' in log and 'tools' in log), log[-1000:]
                    missing[target] = {'exit':row['exit'],'end':log.splitlines()[-4:]}
                return {'manager':manager,'manager_calls':stub.with_suffix('.calls').read_text().splitlines(),'worker_sha256':expected,'after_uninstall':final,'legacy_requires_aggregate':missing}
            legacy_round = call('legacy-round','run',True)
            assert legacy_round['status']=='succeeded' and legacy_round['requests_consumed']==2
            legacy_install = call('legacy-install','install',True)
            assert legacy_install['status']=='installed' and legacy_install['notification']=={'status':'queued','service_installed':True}
            assert call('legacy-uninstall','uninstall')=={'status':'uninstalled'}
            assert not Path('tools').exists() and not Path('build/tools-releases').exists()
            calls = stub.with_suffix('.calls').read_text().splitlines()
            assert calls
            return {'manager':manager,'manager_calls':calls,'worker_sha256':expected,'after_uninstall':final,'legacy_provider':legacy_install['provider']}
        finally:
            os.environ['PATH'] = originals
