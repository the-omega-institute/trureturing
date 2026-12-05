"""Exercise the documented fork entry on the pinned candidate, rollback and restored host."""
import hashlib, json, os, platform, runpy, shutil, subprocess, sys
from pathlib import Path
here=Path(__file__).resolve().parent
helper=runpy.run_path(str(here/'reference.py'))
plan=json.loads((here/'plan.json').read_bytes());kind=os.environ['FORK_HOST_KIND'];case=plan['hosts'][kind]
root=Path(os.environ['RUNNER_TEMP']);start=Path.cwd();host=root/'linked-fork-92';out=root/'fork-audit-results'
subprocess.run(['git','worktree','add','--detach',host,case['candidate']],check=True)
if (start/'.lake').exists():shutil.move(start/'.lake',host/'.lake')
os.chdir(host)
os.environ.update(MISE_TRUSTED_CONFIG_PATHS=os.pathsep.join([str(start),str(host)]), LAKE_CACHE_DIR=str(host/'.lake/ci-artifact-cache'))
git=helper['git'];assert git('rev-parse','--absolute-git-dir')!=git('rev-parse','--path-format=absolute','--git-common-dir')
out.mkdir();helper['trace_dotnet'](out)
pin=Path('Meta/fork-frozen/mise.toml');audit=Path('Meta/fork-audit/mise.toml')
assert git('diff','--name-only',case['previous'],case['candidate'])==str(pin)
assert git('rev-parse',case['candidate']+'^')==case['previous']
assert helper['status']()==[] and not any(helper['state']()[k] for k in ('tools','archives','pin','stamp'))
audit_package=helper['package'](plan['audit'])
key,arch,_=helper['PLATFORMS'][platform.system(),platform.machine()]
selected=helper['pins']();rows={};frozen={}
for role,revision,expected,signature in [('candidate',case['candidate'],0,'FORK_CHECK_OK'),('rollback',case['previous'],1,helper['MISSING']),('restored',case['candidate'],0,'FORK_CHECK_OK')]:
    git('switch','--quiet','--detach',revision);assert not helper['status']()
    assert {k:v for k,v in helper['pins']().items() if k!=str(pin)}=={k:v for k,v in selected.items() if k!=str(pin)}
    mise=['mise','-C',str(pin.parent.resolve())];subprocess.run(mise+['install','http:trureturing-fork-frozen'],check=True)
    binary=Path(subprocess.check_output(mise+['which','trureturing-fork-frozen','--tool','http:trureturing-fork-frozen'],text=True).strip())
    assert binary.is_absolute()
    frozen[role]=helper['digest'](binary.parent.parent/'libexec/trureturing-truth-export')
    if role!='rollback':assert frozen[role]==plan['frozen']['jobs'][arch]['native_sha256']
    archive=out/'archive' if role=='candidate' else None
    rows[role]=helper['execute'](out,role,revision,expected=expected,message=signature,archived=archive)
    trace=(out/(role+'.trace')).read_text()
    assert '\tfork-frozen-inputs\t' in trace
    if role=='candidate':
        inventory,=[ln for ln in trace.splitlines() if ln.endswith('/trureturing-interface-inventory') and '\t' not in ln]
        sources=json.loads(subprocess.check_output([inventory,'--ledger-sources',host]))
        assert sources and len(sources)==len({x['path'] for x in sources})
        command=['mise','-C',str(audit.parent.resolve()),'exec','http:trureturing-scribe-fork-audit','--','trureturing-scribe-fork-audit','fork-audit',str(archive/'request.json')]
        env=os.environ|{'SCRIBE_LEAN_INTERFACE_INVENTORY':inventory,'SCRIBE_DOTNET':str(Path(shutil.which('dotnet')).resolve()),'FORK_TRACE':str(out/'archived.trace'),'FORK_CAPTURE':''}
        for name,env2,ok,sig in [('archived',env,True,'FORK_AUDIT'),('unbound',{k:v for k,v in env.items() if k!='SCRIBE_LEAN_INTERFACE_INVENTORY'},False,helper['MISSING'])]:
            run=subprocess.run(command,env=env2,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            (out/(name+'.log')).write_bytes(run.stdout)
            assert (run.returncode==0)==ok and sig.encode() in run.stdout,(name,run.returncode,run.stdout[-600:])
        report=archive/'scoped-lean-report.json'
        evidence={'report':helper['digest'](report),'materials':helper['digest'](Path(str(report)+'.materials.zip')),'sources':{s['path']:hashlib.sha256(bytes(s['bytes'])).hexdigest() for s in sources}}
assert len({r['report'] for r in rows.values()})==1 and rows['candidate']['report']==evidence['report']
result=dict(host=kind,platform=platform.system(),arch=platform.machine(),case=case,rows=rows,audit=audit_package,archive=evidence,native=frozen)
(out/'results.json').write_text(json.dumps(result,indent=2)+'\n')
