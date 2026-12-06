"""Run the contributor's removal entry against a historical registration on a hosted runner."""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tarfile
import tempfile
import tomllib

def cmd(argv, cwd, *, env=None):
    return subprocess.check_output(argv, cwd=cwd, env=env, text=True).strip()

def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def measure(selection, asset, result):
    assert os.environ['GITHUB_ACTIONS'] == 'true' and os.environ['RUNNER_ENVIRONMENT'] == 'github-hosted'
    sources = Path.cwd()
    names = ('historical', 'head', 'rollback', 'restored')
    output = {'refs':{key:selection['base' if key=='historical' else key] for key in names}, 'platform':platform.system(), 'arch':platform.machine(), 'cases':{}}
    assert sha(asset) == selection['aggregate']['sha256']
    with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as scratch:
        folder = Path(scratch).resolve()
        for mode, rev in output['refs'].items():
            main = folder / ('main-' + mode)
            main.mkdir()
            linked = folder / ('linked-' + mode)
            for name in ['Makefile','.gitignore','.chrono-harness/worktree.json'] + ([] if mode=='historical' else ['Meta/worktree-uninstall/mise.toml']):
                target = main / name
                target.parent.mkdir(exist_ok=True, parents=True)
                target.write_bytes(subprocess.check_output(['git','show',rev+':'+name],cwd=sources))
            cmd(['git','init','-qb','dev'],main)
            cmd(['git','add','.'],main)
            cmd(['git','-c','user.email=fixture@example.com','-c','user.name=Fixture','commit','-qm','Uninstaller fixture'],main)
            cmd(['git','worktree','add','-q','--detach',str(linked),'HEAD'],main)
            state = main/'.git/worktree-maintenance'
            (state/'requests').mkdir(parents=True)
            pending = state/'requests/pending'
            pending.write_text('owned\n')
            last = state/'status.json'
            last.write_text('{"status":"succeeded"}\n')
            label = 'org.trureturing.worktree-maintenance.' + hashlib.sha256(os.fsencode(state)).hexdigest()[:16]
            mac = platform.system() == 'Darwin'
            manager = 'launchd' if mac else 'systemd'
            target = f'gui/{os.getuid()}/{label}' if mac else label
            home = Path.home()
            units = ([home/'Library/LaunchAgents'/(label+'.plist')] if mac else
                     [home/'.config/systemd/user'/(label+'.'+ext) for ext in ('service','path','timer')])
            record = state/'service.json'
            data = {'manager':manager, 'target':target,'files':list(map(str,units)),'scope':'user-login','provider':'legacy'}
            bin_dir = folder / ('manager-' + mode)
            bin_dir.mkdir()
            stub = bin_dir / ('launchctl' if mac else 'systemctl')
            stub.write_text("""#!/usr/bin/env python3
import json, pathlib, sys
base = pathlib.Path(__file__).resolve().parent
with (base/'calls').open('a') as stream:
    stream.write(json.dumps(sys.argv[1:])+'\\n')
if (base/'refuse').exists():
    print('fixture service manager refused',file=sys.stderr)
    sys.exit(1)
""")
            stub.chmod(0o755)
            env = dict(os.environ,PATH=str(bin_dir)+os.pathsep+os.environ['PATH'],MISE_CEILING_PATHS=str(folder),MISE_TRUSTED_CONFIG_PATHS=str(folder))
            row = {}
            argv = ['make','--no-print-directory']
            if mode == 'historical':
                with tarfile.open(asset) as tar:
                    members = [m for m in tar if m.name.startswith('tools/')]
                    tar.extractall(linked, members=members, filter='data')
                argv += ['-C','tools']
            else:
                profile = 'Meta/worktree-uninstall'
                cmd(['mise','-C',profile,'install','http:chrono-worktree'],linked,env=env)
                binary = Path(cmd(['mise','-C',profile,'which','chrono-worktree','--tool','http:chrono-worktree'],linked,env=env))
                binding = tomllib.loads((linked/profile/'mise.toml').read_text())['tools']['http:chrono-worktree']
                expected = binding['platforms']['macos-arm64' if mac else 'linux-x64']['checksum']
                assert expected == 'sha256:' + sha(binary)
                row['binary'] = expected
            argv.append('worktree-maintenance-uninstall')
            def invoke(key,expected):
                p=subprocess.run(argv,cwd=linked,env=env,text=True,capture_output=True,timeout=90)
                row[key]={'exit':p.returncode,'stdout':p.stdout.strip(),'stderr':p.stderr.strip()}
                assert p.returncode==expected, (mode,key,p.stdout,p.stderr)
            calls=bin_dir/'calls'
            initial=[]
            try:
                for unit in units:
                    unit.parent.mkdir(exist_ok=True,parents=True)
                    with unit.open('x') as stream:
                        stream.write('historical clone registration fixture\n')
                    initial.append(unit)
                if mode in ('head','restored'):
                    record.write_text(json.dumps(data | {'target':target+'.wrong'}))
                    invoke('wrong_target',2)
                    assert not calls.exists() and all(u.is_file() for u in units)
                record.write_text(json.dumps(data))
                if mode=='rollback':
                    invoke('previous_command',2)
                    assert record.is_file() and not calls.exists() and all(u.is_file() for u in units)
                else:
                    block=bin_dir/'refuse'
                    block.touch()
                    invoke('manager_refused',2)
                    assert calls.is_file() and record.is_file() and all(u.is_file() for u in units)
                    block.unlink()
                    calls.unlink()
                    invoke('retry',0)
                    assert json.loads(row['retry']['stdout'])=={'status':'uninstalled'}
                    expect=[['bootout',target]] if mac else [['--user','disable','--now',label+'.path',label+'.timer'],['--user','stop',label+'.service']]
                    row['manager_calls']=[json.loads(s) for s in calls.read_text().splitlines()]
                    assert row['manager_calls']==expect and not record.exists() and not any(u.exists() for u in units)
                assert pending.read_text()=='owned\n' and json.loads(last.read_bytes())=={'status':'succeeded'}
                if mode!='historical':
                    assert not (linked/'tools').exists() and not (main/'tools').exists()
            finally:
                for unit in initial:
                    unit.unlink(missing_ok=True)
            output['cases'][mode]=row
            result.write_text(json.dumps(output,indent=2)+'\n')
    assert output['cases']['head']['binary']==output['cases']['restored']['binary']!=output['cases']['rollback']['binary']

if __name__=='__main__':
    measure(json.loads(Path(sys.argv[1]).read_bytes()),Path(sys.argv[2]),Path(sys.argv[3]))
