"""Replay the documented command in a new repository and private artifact roots."""
from pathlib import Path
from hashlib import sha256
import json
import os
import shutil
import subprocess
import tarfile
import sys
import tempfile
import time

SOURCE = Path(__file__).resolve().parent
ROOT = Path(os.environ['RUNNER_TEMP']).resolve()
OUTPUT = ROOT / 'documented-clean-all-results'
OUTPUT.mkdir(exist_ok=True)
assert os.environ['GITHUB_ACTIONS'] == 'true'
digest = lambda p: sha256(p.read_bytes()).hexdigest()

def git(repo, *args):
    return subprocess.check_output(['git','-C',repo,*args], text=True).strip()

def output(path, value):
    path.write_text(json.dumps(value, indent=2)+'\n')

def clean_command(repo, env, out, tag, *extra):
    command = ['make','-C','tools','clean-all',*extra]
    result = subprocess.run(command,cwd=repo,env=env,capture_output=True)
    (out/(tag+'.stdout')).write_bytes(result.stdout)
    (out/(tag+'.stderr')).write_bytes(result.stderr)
    output(out/(tag+'.command.json'),dict(args=command,exit=result.returncode))
    print(tag,result.returncode,result.stdout.decode(errors='replace')[-800:],result.stderr.decode(errors='replace')[-900:],flush=True)
    return result

def run(phase, pin):
    with tempfile.TemporaryDirectory(prefix='clean-all-fixture-',dir=ROOT) as temp:
        root=Path(temp).resolve()
        assert root.parent==ROOT
        out=OUTPUT/phase
        out.mkdir()
        repo=root/'repo'
        repo.mkdir()
        package=ROOT/('clean-all-issued-'+pin['sha256']+'.tar.gz')
        assert digest(package)==pin['sha256']
        with tarfile.open(package) as archive:
            assert all(not Path(name).is_absolute() and '..' not in Path(name).parts for name in archive.getnames())
            archive.extractall(repo,filter='data')
        for name in ('global.json','Directory.Build.props','Directory.Packages.props'):
            shutil.copyfile(SOURCE/name,repo/name)
        original_commands={name:digest(repo/name) for name in ('tools/Makefile','tools/scripts/host-cleanup.py','tools/scripts/clean-lanes.sh','tools/StrataLint.Cli/Commands/Worktrees/CleanLanesCommand.cs')}
        git(repo,'init','-q')
        git(repo,'config','user.name','Cleanup fixture')
        git(repo,'config','user.email','fixture@invalid')
        (repo/'retained.lean').write_text('theorem retained : True := trivial\n')
        git(repo,'add','--','retained.lean','global.json')
        git(repo,'commit','-qm','Register disposable fixture')
        git(repo,'update-ref','refs/remotes/origin/dev','HEAD')
        lane=root/'registered'
        git(repo,'worktree','add','-q','-b','fixture-lane',str(lane))
        (lane/'retained.lean').write_text('theorem changed : True := trivial\n')
        codex=root/'codex-fixture'
        sshx=root/'sshx-fixture'
        tmp=root/'selected temp with spaces'
        outside=root/'retained outside'
        scratch=root/'runtime'
        for p in (codex/'log',sshx,tmp,outside,scratch):p.mkdir(parents=True)
        old=[codex/'log/sweep.log', sshx/('a'*24), tmp/'old text']
        fresh=tmp/'recent text'
        target=outside/'sentinel'
        for p in [*old,fresh,target]:p.write_text(p.name)
        old_time=time.time()-3*24*3600
        for p in old:os.utime(p,(old_time,old_time))
        link=tmp/'outside-link'
        link.symlink_to(target)
        protected=[fresh,target,link,lane/'retained.lean']
        def retained():return {str(p.relative_to(root)):(digest(p),p.is_symlink()) for p in protected}
        def inventory():return git(repo,'worktree','list','--porcelain')
        before=retained()
        registered=inventory()
        env=os.environ|{'CLEAN_CODEX_HOME':str(codex),'CLEAN_SSHX_HOME':str(sshx),'CLEAN_TMP_ROOT':str(tmp),'TMPDIR':str(scratch),'TRURETURING_MAINTENANCE_LOG_DIR':str(root/'audit'),'VERBOSE':'1','DOTNET_CLI_TELEMETRY_OPTOUT':'1'}
        assert all(Path(env[k]).is_relative_to(root) for k in ('CLEAN_CODEX_HOME','CLEAN_SSHX_HOME','CLEAN_TMP_ROOT','TMPDIR'))
        invalid=clean_command(repo,env,out,'invalid','FORCE=2')
        assert invalid.returncode!=0 and b'FORCE must be 0 or 1' in invalid.stderr
        def records(result):
            rows=[json.loads(line) for line in result.stdout.splitlines() if line.startswith(b'{')]
            summary,=[r for r in rows if r.get('event')=='host_cleanup_summary']
            lanes,=[r for r in rows if r.get('event')=='clean_lanes_summary']
            assert lanes['scope']=='lanes_only' and lanes['status']==summary['status']=='succeeded' and summary['worktree_exit']==0
            return {row['path']:row for row in rows if row.get('event')=='host_cleanup_item'},summary
        for name,force,wanted in [('preview','0','would_remove'),('execute','1','removed'),('repeat','1',None)]:
            result=clean_command(repo,env,out,name,'FORCE='+force)
            assert result.returncode==0
            items,summary=records(result)
            assert retained()==before and inventory()==registered
            for p in old:
                if wanted:assert items[str(p)]['action']==wanted
                else:assert str(p) not in items
                assert p.exists()==(name=='preview')
        output(out/'verified.json',dict(phase=phase,pin=pin,commands=original_commands,removed=[str(p.relative_to(root)) for p in old],preserved=before,branch=git(lane,'rev-parse','--abbrev-ref','HEAD')))
        return original_commands

pins={p:json.loads((SOURCE/(p+'.json')).read_bytes()) for p in ('current','previous')}
if sys.argv[1:]==['download']:
    for pin in pins.values():
        temp=ROOT/('clean-all-issued-'+pin['sha256']+'.tar.gz')
        subprocess.run(['gh','release','download',pin['version'],'-R','the-omega-institute/trureturing-tools','--pattern','trureturing-tools.tar.gz','--output',temp],check=True)
        assert digest(temp)==pin['sha256']
    sys.exit(0)
if sys.platform=='linux':
    assert Path('/proc/1/cmdline').read_bytes().split(b'\0')[-2].endswith(b'baseline.py')
result=[run(name,pins[p]) for name,p in [('selected','current'),('rolled-back','previous'),('restored','current')]]
assert result[0]==result[1]==result[2]
output(OUTPUT/'accepted.json',dict(host='885906916f69fc81219278828294ebb131c946d9',pins=pins,commands=result[0]))
