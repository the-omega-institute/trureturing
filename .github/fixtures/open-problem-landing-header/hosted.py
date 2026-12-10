"""Replay the installed landing caller’s exact pre-commit header stage on one actual host revision."""
import hashlib,json,os,subprocess,sys,tarfile
from pathlib import Path
host=Path(sys.argv[1]).resolve();fixture=Path(sys.argv[2]).resolve();out=Path(os.environ['RUNNER_TEMP'])/'landing-header';out.mkdir()
binding=json.loads((fixture/'binding.json').read_bytes())
sha=lambda b:hashlib.sha256(b).hexdigest()
def run(*args, **kw):
 return subprocess.run(list(map(str,args)),cwd=host,**kw)
def read(*args):
 return subprocess.check_output(list(map(str,args)),cwd=host)
assert read('git','rev-parse','HEAD').decode().strip()==binding['head']
lock=host/'Meta/tools-release.json';selected=json.loads(lock.read_bytes())
assert selected['source_sha']==binding['aggregate']['source_sha'] and selected['sha256']==binding['aggregate']['sha256']
run('python3','.github/scripts/install-tools.py','--archive-only',check=True)
caller=Path('tools/scripts/agent/openproblem/op-land.sh')
new=(host/caller).read_bytes()
assert sha(new)==binding['candidate']
old=(fixture/'old.sh').read_bytes();assert sha(old)==binding['original']
prefix=b'grep -E "Passed!|Failed!" /tmp/op-land-scribe-$$.log | tail -1\n\n'
def gate(data):
 return data.split(prefix,1)[1].split(b'\ngit status --short\n',1)[0]
assert old.replace(gate(old),gate(new))==new
prof=host/'Meta/research-header-check/mise.toml';pin=prof.read_bytes();assert sha(pin)==binding['pin_sha256']
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_ACTIVATE_AGGRESSIVE='1',MISE_YES='1',MOD='D5/S3/Arith/Congruence/SchulteHalfFactorialPrimeCriterion')
for k in ('DATA','CONFIG','STATE','CACHE'):env['MISE_'+k+'_DIR']=str(out/k.lower())
sample=host/(env['MOD']+'.lean');original=sample.read_bytes();bad=original.replace(b'   utility: none',b'   utility:none')
assert bad!=original
misordered=original.replace(b'   utility: none\n',b'').replace(b'   generality: I\n',b'   generality: I\n   utility: none\n')
assert misordered!=original
def observe(label,script,content):
 sample.write_bytes(content)
 x=run('/bin/bash','-u','-c',gate(script).decode(),capture_output=True,env=env,timeout=120)
 (out/(label+'.stdout')).write_bytes(x.stdout);(out/(label+'.stderr')).write_bytes(x.stderr)
 return dict(code=x.returncode,stdout=x.stdout.decode(),stderr=x.stderr.decode())
def pair(label,script):
 return {k:observe(label+'-'+k,script,v) for k,v in [('valid',original),('invalid',bad),('original-incident',misordered)]}
def install():
 run('mise','--quiet','-C',prof.parent,'install','http:trureturing-admission',env=env,check=True)
try:
 baseline=pair('original',old)
 assert baseline['valid']['code']==0 and 'HEADER_EXIT=0' in baseline['valid']['stdout']
 assert baseline['invalid']['code']==6 and baseline['invalid']['stdout'].endswith('HEADER_EXIT=1\nLAND_ABORT_HEADER\n')
 assert baseline['original-incident']['code']==6 and 'LAND_ABORT_HEADER' in baseline['original-incident']['stdout']
 prof.unlink();assert pair('backcompat',new)==baseline
 prof.write_bytes(pin);install()
 assert pair('selected',new)==baseline
 # The following replays only the header stage. Archive withdrawal also removes the historical landing entry itself.
 (host/'tools').rename(out/'withdrawn-tools');lock.rename(out/'withdrawn.lock');assert not (host/caller).exists()
 assert observe('old-withdrawn',old,original)['code']==6
 assert pair('issued-stage',new)==baseline
 prof.write_bytes((fixture/'rollback.toml').read_bytes());install()
 previous=observe('rollback',new,original);assert previous['code']==6 and 'LAND_ABORT_HEADER' in previous['stdout']
 prof.write_bytes(pin);assert pair('restored',new)==baseline
 (out/'result.json').write_text(json.dumps(dict(head=binding['head'],aggregate=selected,release=binding['release']['url'],pin=sha(pin),baseline=baseline,previous=previous,restored=baseline,caller_after_withdrawal=(host/caller).exists()),ensure_ascii=False,indent=2)+'\n')
finally:
 sample.write_bytes(original)
