"""Observe the actual research corpus stage with the host-selected archive and released Scribe."""
from pathlib import Path
import base64, hashlib, json, os, re, subprocess, sys
host=Path(sys.argv[1]).resolve();fixture=Path(sys.argv[2]).resolve()
out=Path(os.environ['RUNNER_TEMP'])/'landing-corpus';out.mkdir()
c=json.loads((fixture/'binding.json').read_bytes())
def cmd(*args,**kwargs):return subprocess.check_output(list(map(str,args)),cwd=host,**kwargs)
def sha(b):return hashlib.sha256(b).hexdigest()
assert cmd('git','rev-parse','HEAD').decode().strip()==c['head']
aggregate=host/'Meta/tools-release.json';assert json.loads(aggregate.read_bytes())==c['aggregate']
cmd('python3','.github/scripts/install-tools.py','--archive-only')
config=host/'Meta/research-renderer-corpus/mise.toml';pin=config.read_bytes();assert sha(pin)==c['pin_sha256']
env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_CEILING_PATHS':str(host),'MISE_YES':'1','DOTNET_CLI_UI_LANGUAGE':'en-US','VSLANG':'1033'}
for kind in ('DATA','CONFIG','CACHE','STATE'): env['MISE_'+kind+'_DIR']=str(out/kind.lower())
def stage(s):
    anchor='if [ -f Meta/research-renderer-corpus/mise.toml ]; then'
    if anchor not in s:anchor='dotnet test tools/tests/StrataLint.Scribe.Tests/StrataLint.Scribe.Tests.csproj'
    start=s.index(anchor)
    return s[start:s.index('\n',s.index('grep -E "Passed!|Failed!"',start))]
programs={}
for name,pair in c['files'].items():
    old=(fixture/('old-'+name)).read_bytes();new=(host/'tools/scripts/agent/openproblem'/name).read_bytes()
    assert sha(old)==pair['original'] and sha(new)==pair['selected']
    programs[name]=[stage(old.decode()),stage(new.decode())]
def both(label,which,print_digest=False):
    records={}
    for name,s in programs.items():
        prefix='op-land' if name=='op-land.sh' else 'op-amend'
        log=f'/tmp/{prefix}-scribe-$$.log'
        proc=subprocess.run(['bash','-u','-c',s[which]+f'\ncat {log} >&2\nrm -f {log}\n'],cwd=host,env=env|({'STRATALINT_PRINT_RENDERER_CONTRACT':'1'} if print_digest else {}),capture_output=True,timeout=300)
        (out/(name+'-'+label+'.stdout')).write_bytes(proc.stdout);(out/(name+'-'+label+'.stderr')).write_bytes(proc.stderr)
        summary=proc.stdout.decode();seen=re.search(r'Total:\s*(\d+)',summary)
        records[name]=dict(exit=int(re.search(r'SCRIBE_TEST_EXIT=(\d+)',summary)[1]),count=int(seen[1]) if seen else 0)
        if print_digest:assert b'RENDERER_CONTRACT_SHA256=23d6e96decd4fe98c297ae13b3ef1c188db62ce7a02badd772ca6915e6608ea5' in proc.stderr
    return records
def install():cmd('mise','--quiet','-C',config.parent,'install','http:trureturing-scribe',env=env)
results={}
config.unlink();results['original']=both('original',0);assert all(v==dict(exit=0,count=2) for v in results['original'].values())
results['legacy']=both('legacy',1);assert results['legacy']==results['original']
(host/'tools').rename(out/'withdrawn-tools');aggregate.rename(out/'withdrawn-lock')
results['withdrawn']=both('withdrawn',0);assert all(v['exit']!=0 and v['count']==0 for v in results['withdrawn'].values())
config.write_bytes(pin);install();results['installed']=both('installed',1);assert results['installed']==results['original']
results['digest']=both('digest',1,True);assert all(v==dict(exit=1,count=2) for v in results['digest'].values())
config.write_bytes((fixture/'rollback.toml').read_bytes());install();results['rollback']=both('rollback',1);assert all(v==dict(exit=2,count=0) for v in results['rollback'].values())
config.write_bytes(pin);results['restored']=both('restored',1);assert results['restored']==results['original']
(out/'result.json').write_text(json.dumps(dict(head=c['head'],aggregate=c['aggregate'],pin=sha(pin),release=c['release']['release'],results=results),indent=2)+'\n')
