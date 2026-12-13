"""Exercise the packaged allocation shell against the host's committed maintenance queue."""
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import uuid
from pathlib import Path

def run(args, cwd, env=None):
    return subprocess.run(list(map(str, args)), cwd=cwd, env=env, capture_output=True, text=True)

def ok(args, cwd, env=None):
    result = run(args, cwd, env)
    assert result.returncode == 0, (args, result.stderr, result.stdout)
    return result.stdout.strip()

def verify(host_inputs, old_archive, selected, output, packages=None, retained=None):
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder).resolve()
        primary = root/'primary checkout'
        shutil.copytree(host_inputs, primary)
        ok(['git', 'init', '-qb', 'dev'], primary)
        ok(['git', 'add', '.'], primary)
        ok(['git', '-c', 'user.name=fixture', '-c', 'user.email=fixture@example.invalid', 'commit', '-qm', 'host configuration'], primary)
        host = root/'linked checkout'
        ok(['git', 'worktree', 'add', '--detach', host], primary)
        with tarfile.open(old_archive) as package:
            historical_entry = package.extractfile('tools/scripts/worktree-init.sh').read()
            historical_bytes = package.extractfile('tools/scripts/worktree/worktree_maintenance.py').read()
            if not packages:
                package.extractall(host, filter='data')
        entry = host/'tools/scripts/worktree-init.sh'
        old = historical_entry
        new = selected.read_bytes()
        assert new != old
        historical_module = host/'tools/scripts/worktree/worktree_maintenance.py'
        queue = primary/'.git/worktree-maintenance/requests'
        fake = root/'disk'
        fake.mkdir()
        (fake/"python3").symlink_to(sys.executable)
        (fake/'sitecustomize.py').write_text("import os, shutil\nif 'PROBE_FREE' in os.environ:\n value=int(os.environ['PROBE_FREE'])\n shutil.disk_usage=lambda path:shutil._ntuple_diskusage(100,100-value,value)\n")
        # Observe the normal handoff at exactly the dotnet boundary used by the existing allocator test.
        recorder = fake/'dotnet'
        recorder.write_text('#!'+sys.executable+'\nimport json,os,sys\nopen(os.environ["OBSERVE_DOTNET"],"w").write(json.dumps([os.getcwd(),sys.argv[1:]]))\n')
        recorder.chmod(0o755)
        marker = root/'called.json'
        env = dict(os.environ, MISE_TRUSTED_CONFIG_PATHS=str(root), MISE_CEILING_PATHS=str(root),
                   PATH=str(fake)+os.pathsep+os.environ['PATH'], PYTHONPATH=str(fake),
                   OBSERVE_DOTNET=str(marker), PROBE_FREE='4')
        args = ['/bin/bash', entry, 'governance', 'allocator-notify', root/'allocation target', 'HEAD', '0']
        receipt = {}
        for label, source, independent in [('historical', old, False), ('selected', new, True), ('rollback', old, False), ('restored', new, True)]:
            if packages:
                pin, package = packages[int(independent or bool(retained and label=='rollback'))]
                (host/'Meta/tools-release.json').write_text(json.dumps(pin, indent=2)+'\n')
                ok([sys.executable, '-I', '-B', host/'.github/scripts/install-tools.py', '--archive', package, '--archive-only'], host, env)
                assert (host/'tools/.release-sha256').read_text().strip()==pin['sha256']
                if retained and label!='historical':
                    if label=='rollback':
                        assert entry.read_bytes()==new
                        entry.write_bytes(old)
                    assert all(hashlib.sha256((host/p).read_bytes()).hexdigest()==digest for p,digest in retained.items())
                assert entry.read_bytes()==source
            else:
                entry.write_bytes(source)
            if independent:
                historical_module.unlink()
            else:
                historical_module.write_bytes(historical_bytes)
            before = set(queue.glob('*'))
            got = run(args, root, env)
            added = set(queue.glob('*'))-before
            assert got.returncode == 73 and 'WORKTREE_LOW_DISK' in got.stderr and not marker.exists(), (label, got)
            assert len(added)==1, (label, got, added)
            event, = added
            assert uuid.UUID(hex=event.name).version == 4 and event.stat().st_mode & 0o777 == 0o600
            assert event.read_bytes()==b'' and not (root/'allocation target').exists()
            receipt[label]=dict(exit=got.returncode, recipient='git-common-dir/worktree-maintenance/requests',
                                queued=len(added), archive_module_present=historical_module.exists(), request_mode='0600')
            if independent:
                historical_module.write_bytes(historical_bytes)
        before=set(queue.glob('*'))
        # A failed notification must leave the allocation refusal intact.
        queued=queue.with_name('saved-requests')
        queue.rename(queued)
        queue.write_text('not a directory')
        failed = run(args, root, env)
        assert failed.returncode==73 and 'WORKTREE_LOW_DISK' in failed.stderr and not marker.exists()
        queue.unlink()
        queued.rename(queue)
        assert set(queue.glob('*'))==before
        receipt['notification_failure']=dict(exit=failed.returncode, queued=0)
        for label,free,override in [('enough_disk','5','0'),('explicit_override','4','1')]:
            result=run([*args[:-1],override],root,dict(env,PROBE_FREE=free))
            assert result.returncode==0 and set(queue.glob('*'))==before,(result, label)
            directory,forwarded=json.loads(marker.read_text())
            assert directory==str(host) and forwarded==['run','--project','tools/StrataLint.Cli/StrataLint.Cli.csproj','--configuration','Release','--','worktree','--kind','governance','--name','allocator-notify','--path',str(root/'allocation target'),'--base','HEAD']
            marker.unlink()
            receipt[label]=dict(exit=0, queued=0, observed='original dotnet argv and host checkout')
        # Run the host's released queue consumer on the events from both generations.
        round_command=['make','--no-print-directory','worktree-maintenance-run']
        if (platform.system(),platform.machine()) not in [('Darwin','arm64'),('Linux','x86_64')]:
            round_command.append('WORKTREE_CLEANUP=legacy')
        consume=ok(round_command,host,env)
        result=json.loads(consume.strip().splitlines()[-1])
        assert result['status']=='succeeded' and result['requests_consumed']==4 and not list(queue.glob('*')),result
        receipt['consumed']=result['requests_consumed']
        if retained:
            receipt['retained_on_rollback']=retained
        output.write_text(json.dumps(receipt,indent=2)+'\n')

if __name__=='__main__':
    verify(*[Path(arg).resolve() for arg in sys.argv[1:]])
