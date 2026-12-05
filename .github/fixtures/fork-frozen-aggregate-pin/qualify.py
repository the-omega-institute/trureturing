"""Call the installed aggregate fork command before, during and after a single frozen pin rollback."""
from pathlib import Path
import hashlib, json, os, platform, runpy, shutil, subprocess, sys, tomllib
here=Path(__file__).resolve().parent
helpers=runpy.run_path(str(here/'reference.py')); plan=json.loads((here/'plan.json').read_bytes())
kind=os.environ['FORK_HOST_KIND'];case=plan['hosts'][kind];temp=Path(os.environ['RUNNER_TEMP']);host=temp/'linked-frozen-pin';start=Path.cwd()
subprocess.run(['git','worktree','add','--detach',host,case['candidate']],check=True)
if (start/'.lake').exists():shutil.move(start/'.lake',host/'.lake')
os.chdir(host)
os.environ.update(MISE_TRUSTED_CONFIG_PATHS=os.pathsep.join([str(start),str(host)]),LAKE_CACHE_DIR=str(host/'.lake/ci-artifact-cache'))
out=temp/'fork-audit-results';out.mkdir();helpers['trace_dotnet'](out);git=helpers['git']
assert git('rev-parse','--absolute-git-dir')!=git('rev-parse','--path-format=absolute','--git-common-dir')
pin='Meta/fork-frozen/mise.toml'; lock=Path('Meta/tools-release.json');entry='tools/scripts/lean-fork-contribute/scripts/check.py'
assert git('diff','--name-only',case['previous'],case['candidate'])==pin
assert git('rev-parse',case['candidate']+'^')==case['previous']
assert git('rev-parse',case['previous']+':'+str(lock))==git('rev-parse',case['candidate']+':'+str(lock))
release=json.loads(lock.read_bytes());assert not Path('tools/.release-sha256').exists()
subprocess.run(['make','install-tools'],check=True)
assert Path('tools/.release-sha256').read_text().strip()==release['sha256']
assert entry in Path('skills/lean-fork-contribute/SKILL.md').read_text()
assert 'trureturing-fork-frozen' in Path('tools/scripts/lean-fork-contribute/assets/ScopedHost.cs.template').read_text()
key,arch,_=helpers['PLATFORMS'][platform.system(),platform.machine()];rows={}
for role in ('candidate','rollback','restored'):
    revision=case['previous' if role=='rollback' else 'candidate'];git('switch','--quiet','--detach',revision)
    assert not helpers['status']() and json.loads(lock.read_text())==release
    config=tomllib.loads(Path(pin).read_text())['tools']['http:trureturing-fork-frozen'];mise=['mise','-C',str(Path(pin).parent.resolve())]
    subprocess.run(mise+['install','http:trureturing-fork-frozen'],check=True)
    binary=Path(subprocess.check_output(mise+['which','trureturing-fork-frozen','--tool','http:trureturing-fork-frozen'],text=True).strip())
    if role!='rollback':
        assert config['platforms'][key]['checksum']=='sha256:'+plan['frozen']['files']['trureturing-fork-frozen-'+arch+'.tar.gz']
        assert helpers['digest'](binary.parent.parent/'libexec/trureturing-truth-export')==plan['frozen']['jobs'][arch]['native_sha256']
    trace=out/(role+'.trace');env=os.environ|{'FORK_TRACE':str(trace),'FORK_CAPTURE':''}
    args=[sys.executable,entry,'--repository',str(host),'--base',revision,'--module',helpers['ARENA']]
    with (out/(role+'.log')).open('wb') as log:
        result=subprocess.run(args,env=env,stdout=log,stderr=subprocess.STDOUT)
    diagnostics=(out/(role+'.log')).read_text(errors='replace')
    report=Path('.lake/build/stratalint/scoped-lean-report.json')
    row=dict(head=revision,exit=result.returncode,report=helpers['digest'](report) if report.exists() else None,stamp=Path('tools/.release-sha256').read_text().strip(),version=config['version'],args=args)
    (out/(role+'.json')).write_text(json.dumps(row,indent=2)+'\n')
    assert result.returncode==0 and 'FORK_CHECK_OK' in diagnostics and '\tfork-frozen-inputs\t' in trace.read_text(),(role,diagnostics[-700:])
    assert row['stamp']==release['sha256'] and row['report']
    changed=git('diff','--name-only','HEAD').splitlines();assert not set(changed)-{str(helpers['MARKDOWN'])}
    if changed:
        (out/(role+'-markdown.patch')).write_text(git('diff','--',*changed)+'\n');git('restore','--',*changed)
    rows[role]=row
assert len({row['report'] for row in rows.values()})==1
(out/'results.json').write_text(json.dumps(dict(kind=kind,platform=platform.system(),machine=platform.machine(),case=case,lock=release,rows=rows),indent=2)+'\n')
