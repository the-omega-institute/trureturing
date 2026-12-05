"""Replay the real Make test entry with original, selected and reverted admission."""
import hashlib,json,os,shutil,subprocess,sys,tempfile
from pathlib import Path
host=Path.cwd()
out=Path(os.environ['ADMISSION_RESULTS']).resolve();out.mkdir(parents=True,exist_ok=True)
refs={k:os.environ['ADMISSION_'+k.upper()] for k in ('base','head','rollback')}
package='Meta/current-admission/mise.toml';oldpin='Meta/tools-release.json'
def git(*args,**kw):return subprocess.check_output(['git',*args],**kw).decode().strip()
def sha(v):return hashlib.sha256(v).hexdigest()
assert git('diff','--name-only',refs['head'],refs['rollback'])==package
initial=git('rev-parse','HEAD')
assert not git('status','--porcelain')
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),DOTNET_CLI_USE_MSBUILD_SERVER='0',MSBUILDDISABLENODEREUSE='1',SCRIBE_DOTNET=shutil.which('dotnet'))
env.pop('TRURETURING_ADMISSION',None);env.pop('TRURETURING_SCRIBE_PROJECTION',None)
def without_pin(rev):
    with tempfile.TemporaryDirectory(dir=out) as scratch:
        index=env|{'GIT_INDEX_FILE':scratch+'/index'};git('read-tree',rev,env=index)
        git('update-index','--force-remove','--',oldpin,env=index)
        tree=git('write-tree',env=index)
    return git('commit-tree',tree,'-p',rev,'-m','Verify this current-admission component without the tools aggregate')
rows=[]
def run(label,revision,base,case):
    p=subprocess.run(['make','test','BASE='+base],env=env,capture_output=True)
    (out/(label+'.stdout')).write_bytes(p.stdout);(out/(label+'.stderr')).write_bytes(p.stderr)
    results=[json.loads(line) for line in p.stdout.splitlines() if line.startswith(b'{"executed":')]
    messages=[(x['RuleId']['Value'],x['Path'],x['Message']) for x in results[0]['diagnostics']] if results else []
    rows.append(dict(case=label,revision=revision,base=base,exit=p.returncode,admission=len(results),
        rules=results[0]['executed'] if results else [],diagnostics=messages,stdout_sha256=sha(p.stdout),stderr_sha256=sha(p.stderr),missing_pin=b'Meta/tools-release.json' in p.stderr))
    print(label,p.returncode,len(messages),p.stderr.decode(errors='replace')[-420:],flush=True)
    assert not (host/'tools').exists() and not (host/'build/tools-releases').exists()
    if case=='candidate' and base!='invalid-admission-base':
        assert len(results)==1 and len(results[0]['executed'])>=15 and messages,(label,p.stderr[-1200:],p.stdout[-400:])
        assert any('REG-MANIFEST-MISSING' in x[-1] for x in messages)
        assert not any('missing producer registration' in x[-1] for x in messages)
    else:
        assert p.returncode and not results
        if case!='candidate':assert b'Meta/tools-release.json' in p.stderr
    assert not git('status','--porcelain')
try:
    for name,k in [('original','base'),('candidate','head'),('rollback','rollback')]:
        rev=without_pin(refs[k])
        git('switch','--quiet','--detach',rev)
        run(name+'-empty',rev,rev,name)
        if name=='candidate':
            file='README.md';text=(host/file).read_bytes()
            (host/file).write_bytes(text+b'\n')
            git('add','--',file);git('commit','-qm','Select a repository documentation change for admission')
            run(name+'-docs',git('rev-parse','HEAD'),rev,name)
            run(name+'-bad-base',git('rev-parse','HEAD'),'invalid-admission-base',name)
    assert rows[0]['missing_pin'] and rows[-1]['missing_pin']
    assert sorted(rows[1]['diagnostics'])==sorted(rows[2]['diagnostics'])
finally:
    git('switch','--quiet','--detach',initial)
    assert not git('status','--porcelain')
f=out/'results.part';f.write_text(json.dumps(dict(refs=refs,rows=rows),indent=2)+'\n');f.replace(out/'results.json')
