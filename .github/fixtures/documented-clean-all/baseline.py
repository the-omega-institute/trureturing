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
    trace_env=env|{'PYTHONPATH':str(SOURCE),'CLEAN_ACTIVITY_FIXTURE':str(repo.parent),'CLEAN_ACTIVITY_TRACE':str(out/(tag+'-activity.jsonl'))}
    result = subprocess.run(command,cwd=repo,env=trace_env,capture_output=True)
    (out/(tag+'.stdout')).write_bytes(result.stdout)
    (out/(tag+'.stderr')).write_bytes(result.stderr)
    output(out/(tag+'.command.json'),dict(args=command,exit=result.returncode))
    print(tag,result.returncode,result.stdout.decode(errors='replace')[-800:],result.stderr.decode(errors='replace')[-900:],flush=True)
    return result

def candidate_assets():
    program_repo='chrono-harness/chrono-harness-worktree'
    plat='linux-x86_64' if sys.platform=='linux' else 'macos-aarch64'
    for label in ['component','component-previous']:
        release=json.loads((SOURCE/(label+'.json')).read_bytes())
        asset,=[a for a in release['assets'] if a['name']=='chrono-worktree-'+plat]
        temp=ROOT/(label+'-chrono-worktree')
        subprocess.run(['gh','release','download',release['tag'],'-R',program_repo,'--pattern',asset['name'],'--output',temp],check=True)
        assert 'sha256:'+digest(temp)==asset['digest']
        temp.chmod(0o755)
    candidate=json.loads((SOURCE/'candidate.json').read_bytes())
    checkout=ROOT/'reviewed-tools'
    subprocess.run(['git','init','-q',checkout],check=True)
    git(checkout,'fetch','-q','--no-tags','--depth=1','https://github.com/the-omega-institute/trureturing-tools.git',candidate['source_sha'])
    git(checkout,'checkout','-q','--detach','FETCH_HEAD')
    assert git(checkout,'rev-parse','HEAD')==candidate['source_sha']
    subprocess.run([sys.executable,checkout/'package_release.py','--output-dir',ROOT/'candidate-release'],check=True)
    package=ROOT/'candidate-release/trureturing-tools.tar.gz'
    assert digest(package)==candidate['sha256']
    shutil.copyfile(package,ROOT/('clean-all-issued-'+candidate['sha256']+'.tar.gz'))

def old_registrations(repo,root):
    old_env=os.environ|dict(GIT_AUTHOR_DATE='2001-01-01T00:00:00Z',GIT_COMMITTER_DATE='2001-01-01T00:00:00Z')
    oid=subprocess.check_output(['git','-C',repo,'commit-tree',git(repo,'rev-parse','HEAD^{tree}'),'-m','Age-qualified fixture'],env=old_env,text=True).strip()
    trees={}
    for name in ('old-clean','old-dirty','old-locked'):
        tree=root/name
        git(repo,'worktree','add','-q','-b',name,str(tree),oid)
        trees[name]=tree
    (trees['old-dirty']/'retained.lean').write_text('theorem preserve_this_proof : True := trivial\n')
    git(repo,'worktree','lock','--reason','fixture lock',str(trees['old-locked']))
    return trees

def run(phase, pin):
    with tempfile.TemporaryDirectory(prefix='.clean-all-fixture-',suffix='.noindex',dir=ROOT) as temp:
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
        (root/'.metadata_never_index').touch()
        (repo/'.chrono-harness').mkdir(exist_ok=True)
        shutil.copyfile(SOURCE/'host-worktree.json',repo/'.chrono-harness/worktree.json')
        git(repo,'init','-q')
        git(repo,'config','user.name','Cleanup fixture')
        git(repo,'config','user.email','fixture@invalid')
        (repo/'retained.lean').write_text('theorem retained : True := trivial\n')
        git(repo,'add','--','retained.lean','global.json','.chrono-harness/worktree.json')
        git(repo,'commit','-qm','Register disposable fixture')
        git(repo,'update-ref','refs/remotes/origin/dev','HEAD')
        lane=root/'registered'
        git(repo,'worktree','add','-q','-b','fixture-lane',str(lane))
        (lane/'retained.lean').write_text('theorem changed : True := trivial\n')
        trees=old_registrations(repo,root)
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
        program=ROOT/('component-previous-chrono-worktree' if phase=='rolled-back' else 'component-chrono-worktree')
        selection=[] if phase=='legacy' else ['CLEAN_WORKTREE_PROGRAM='+str(program)]
        branch_before=git(repo,'for-each-ref','--format=%(refname):%(objectname)','refs/heads')
        for name,force,wanted in [('preview','0','would_remove'),('execute','1','removed'),('repeat','1',None)]:
            if name=='execute' and phase in ('selected','restored'):
                script=repo/'tools/scripts/clean-lanes.sh'
                script.rename(script.with_suffix('.unselected'))
            result=clean_command(repo,env,out,name,'FORCE='+force,'BASE=literal label with spaces',*selection)
            failed=phase=='rolled-back' and name!='preview'
            assert result.returncode==(2 if failed else 0),(phase,name,result.returncode)
            rows=[json.loads(line) for line in result.stdout.splitlines() if line.startswith(b'{')]
            summary,=[r for r in rows if r.get('event')=='host_cleanup_summary']
            assert summary['status']==('failed' if failed else 'succeeded') and (summary['worktree_exit']!=0)==failed
            lanes=[r for r in rows if r.get('event')=='clean_lanes_summary']
            if not failed:
                current,=lanes
                assert current['base_revision']=='literal label with spaces' and current['scope']=='lanes_only'
            items={r['path']:r for r in rows if r.get('event')=='host_cleanup_item'}
            for item in old:
                if wanted:assert items[str(item)]['action']==wanted
                else:assert str(item) not in items
                assert item.exists()==(name=='preview')
            assert retained()==before
            assert git(repo,'for-each-ref','--format=%(refname):%(objectname)','refs/heads')==branch_before
            taken={k:v.exists() for k,v in trees.items()}
            if name=='preview' or failed:
                assert all(taken.values()) and inventory()==registered
            elif phase=='legacy':
                assert not any(taken.values()),taken
            else:
                assert taken=={'old-clean':False,'old-dirty':True,'old-locked':True},taken
                assert (trees['old-dirty']/'retained.lean').read_text()=='theorem preserve_this_proof : True := trivial\n'
                assert 'locked fixture lock' in inventory()
            output(out/(name+'-evaluated.json'),dict(trees=taken,summary=summary,lanes=lanes,protected=before,refs=branch_before))
        output(out/'verified.json',dict(phase=phase,pin=pin,commands=original_commands,removed=[str(p.relative_to(root)) for p in old],preserved=before,branch=git(lane,'rev-parse','--abbrev-ref','HEAD')))
        return original_commands

pins={p:json.loads((SOURCE/(p+'.json')).read_bytes()) for p in ('current','previous')}
if sys.argv[1:]==['download']:
    candidate_assets()
    sys.exit(0)
if sys.platform=='linux':
    assert Path('/proc/1/cmdline').read_bytes().split(b'\0')[-2].endswith(b'baseline.py')
candidate=json.loads((SOURCE/'candidate.json').read_bytes())
results={phase:run(phase,candidate) for phase in ('legacy','selected','rolled-back','restored')}
assert all(v==results['legacy'] for v in results.values())
output(OUTPUT/'accepted.json',dict(host='885906916f69fc81219278828294ebb131c946d9',candidate=candidate,commands=results))
