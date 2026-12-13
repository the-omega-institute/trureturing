"""Exercise the membership stage from the installed research script and compare its raw output."""
from pathlib import Path
import hashlib,json,os,subprocess,sys
host,fixture=[Path(v).resolve() for v in sys.argv[1:]]
out=Path(os.environ['RUNNER_TEMP'])/'research-membership';out.mkdir()
c=json.loads((fixture/'binding.json').read_bytes());aggregate=host/'Meta/tools-release.json'
profile=host/'Meta/frozen-membership/mise.toml';entry='tools/scripts/agent/openproblem/op-land.sh';csproj='tools/StrataLint.Cli/StrataLint.Cli.csproj'
module='D5/S3/Analytic/Chebyshev/PositivityThreshold';state=host/('Golden/Frozen/state/'+module+'.lean.json')
sha=lambda b:hashlib.sha256(b).hexdigest()
def cmd(*args,**kw):return subprocess.check_output(list(map(str,args)),cwd=host,**kw)
assert cmd('git','rev-parse','HEAD').decode().strip()==c['head'] and json.loads(aggregate.read_bytes())==c['aggregate']
pin=profile.read_bytes();assert sha(pin)==c['pin_sha256']
cmd('python3','.github/scripts/install-tools.py','--archive-only')
def extract(s):
    start=s.index('\nfi\n',s.index('FROZEN_STATE=MISSING'))+4
    stop=s.index('echo "LEDGER_FROZEN_EXIT=$?"',start)
    return s[start:stop]
prior=(fixture/'old-op-land.sh').read_bytes();new=(host/entry).read_bytes()
assert sha(prior)==c['files']['op-land.sh']['original'] and sha(new)==c['files']['op-land.sh']['selected']
historical,selected=map(lambda p:extract(p.decode()),(prior,new))
env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_CEILING_PATHS':str(host),'DOTNET_CLI_UI_LANGUAGE':'en-US','VSLANG':'1033','PROJECT':csproj,'MSBUILDDISABLENODEREUSE':'1','UseSharedCompilation':'false','DOTNET_CLI_USE_MSBUILD_SERVER':'0'}
for kind in ('DATA','CONFIG','CACHE','STATE'):env['MISE_'+kind+'_DIR']=str(out/kind.lower())
member=state.read_bytes();rows={}
def case(group,stage,name):
    state.write_bytes(member)
    if name=='absent':state.unlink()
    if name=='malformed':state.write_bytes(b'{}\n')
    proc=subprocess.run(['bash','-uc',stage],cwd=host,env=env|{'MOD':'/absolute/Example' if name=='invalid' else module},capture_output=True)
    for k,v in [('stdout',proc.stdout),('stderr',proc.stderr)]:(out/(group+'-'+name+'.'+k)).write_bytes(v)
    result=dict(exit=proc.returncode,stdout=proc.stdout.decode(),stderr=proc.stderr.decode())
    rows.setdefault(group,{})[name]=result
    return result
def four(group,stage):
    for name,expected in [('present',0),('absent',1),('malformed',2),('invalid',2)]:
        result=case(group,stage,name)
        assert result['exit']==expected, (group,name,result)
        if name in ('present','absent'):assert not result['stdout'] and not result['stderr']
        elif name=='invalid':assert result['stderr'].startswith('USAGE: StrataLint ledger-frozen')
        else:assert 'LEDGER_FROZEN_INVALID' in result['stderr']
profile.unlink()
four('original',historical);four('fallback',selected)
(host/'tools').rename(out/'withdrawn-tools');aggregate.rename(out/'withdrawn-pin')
archive=host/'build/tools-releases'
if archive.exists():archive.rename(out/'withdrawn-archive')
assert case('removed',historical,'present')['exit']!=0
profile.write_bytes(pin);cmd('mise','--quiet','-C',profile.parent,'install','http:trureturing-frozen-refresh',env=env)
four('selected',selected)
profile.write_bytes((fixture/'rollback.toml').read_bytes())
cmd('mise','--quiet','-C',profile.parent,'install','http:trureturing-frozen-refresh',env=env)
rollback=case('rollback',selected,'present');assert rollback['exit']==2 and 'usage: trureturing-frozen-refresh' in rollback['stderr']
profile.write_bytes(pin)
four('restored',selected)
assert rows['original']==rows['fallback']==rows['selected']==rows['restored']
(out/'result.json').write_text(json.dumps(dict(head=c['head'],aggregate=c['aggregate'],pin=sha(pin),rows=rows),indent=2)+'\n')
