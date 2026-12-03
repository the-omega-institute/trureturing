"""Compare the installed FILEMAP programs through the real Make entry on one host."""
from pathlib import Path
import hashlib,json,os,subprocess,sys,tomllib
fixture,host,out=map(lambda s:Path(s).resolve(),sys.argv[1:])
out.mkdir(exist_ok=True)
spec=json.loads((fixture/'host-candidate.json').read_bytes())
versions=json.loads((fixture/'registered-profiles.json').read_bytes())
paths=['Meta/ReportProducers/scribe-content.json','Meta/ReportProducers/scribe-published-inputs.json']
scope=out/'scope.json';scope.write_text(json.dumps(dict(paths=paths,actors=True))+'\n')
claim={s.encode()+b':' for s in paths}
profile='Meta/filemap-producer/mise.toml'
def git(loc,*args):return subprocess.check_output(['git',*args],cwd=loc,text=True).strip()
assert git(host,'rev-parse','HEAD')==spec['head']
assert (host/profile).read_text()==versions['candidate']
assert git(host,'diff','--name-only',spec['base'],spec['head'])==profile
bare=out/'no-aggregate'
if not bare.exists():git(host,'worktree','add','--quiet','--detach',str(bare),spec['head'])
if git(bare,'rev-parse','HEAD')==spec['head']:
    git(bare,'rm','--','Meta/tools-release.json')
    git(bare,'-c','user.name=release-replay','-c','user.email=release-replay@users.noreply.github.com','commit','-m','Exercise the Scribe FILEMAP roles without the aggregate')
assert git(bare,'diff','--name-status',spec['head'],'HEAD')=='D\tMeta/tools-release.json'
assert not (bare/'tools/.release-sha256').exists() and not (bare/'build/tools-releases').exists()
summary={};observed={}
try:
    for mode,contents in versions.items():
        for loc in (host,bare):(loc/profile).write_text(contents)
        for area,loc,code in [('installed',host,0),('clean',bare,2)]:
            for selection,args in [('whole',[]),('declarations',['FILEMAP_SCOPE='+str(scope)])]:
                key='-'.join([mode,area,selection])
                env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(loc),MISE_CEILING_PATHS=str(loc.parent),MSBUILDDISABLENODEREUSE='1',DOTNET_CLI_USE_MSBUILD_SERVER='0')
                if sys.platform=='darwin':env['PATH']='/opt/homebrew/bin:'+env['PATH']
                r=subprocess.run(['make','filemap-conform',*args],cwd=loc,env=env,capture_output=True)
                (out/(key+'.stdout')).write_bytes(r.stdout);(out/(key+'.stderr')).write_bytes(r.stderr)
                assert r.returncode==code and b'INFRASTRUCTURE_FAILURE' not in r.stdout+r.stderr,(key,r.returncode,r.stderr[-1300:])
                lines=[s for s in r.stdout.splitlines(keepends=True) if s.startswith(b'FILEMAP-')]
                targeted=[s.decode().strip() for s in lines if any(name in s for name in claim)]
                observed[key]=lines
                summary[key]=dict(exit=code,count=len(lines),targeted=targeted,sha256=hashlib.sha256(b''.join(lines)).hexdigest())
                print(key,code,len(lines),len(targeted),flush=True)
finally:
    for loc in (host,bare):(loc/profile).write_text(versions['candidate'])
for label in ('installed-whole','installed-declarations','clean-whole','clean-declarations'):
    old=observed['previous-'+label]
    assert observed['rollback-scribe-'+label]==old==observed['rollback-checker-'+label]
    own=[s for s in old if any(name in s for name in claim)]
    assert len(own)==(6 if label.startswith('clean') else 0)
    assert observed['candidate-'+label]==[s for s in old if s not in own]
assert not git(host,'status','--porcelain') and not git(bare,'status','--porcelain')
(out/'verified.json').write_text(json.dumps(summary,indent=2)+'\n')
