from hashlib import sha256
from pathlib import Path
import json,os,subprocess,sys,tempfile
host,output,fixture=(Path(arg).resolve() for arg in sys.argv[1:])
c=json.loads((fixture/'binding.json').read_bytes())
expected=json.loads((fixture/'result.json').read_bytes())['stdout']
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host),MISE_QUIET='1',LC_ALL='C')
def call(*args):return subprocess.check_output([str(a) for a in args],cwd=host,env=env)
assert call('git','rev-parse','HEAD').decode().strip()==c['head']
call(sys.executable,'-I','-B',host/'.github/scripts/install-tools.py','--archive-only')
entry=host/'tools/scripts/agent/openproblem/lane.sh'
assert sha256(entry.read_bytes()).hexdigest()==c['blob_sha256']
assert (host/'tools/.release-sha256').read_text().strip()==c['selected']['sha256']
with tempfile.TemporaryDirectory() as folder:
    tree=Path(folder);env.update(LANE_FLIGHT_PREFIX='documented',LANE_RUNS_ROOT=str(tree),LANE_SCRATCH=folder)
    for seat,attempt,conclusion in [('probe-a030101',1,{'mathematical_verdict':'propose'}),('b-a030101',1,{'status':'success'}),('rev-a030101-arch',2,{'verdict':'approve'}),('rev-a030101-qual',7,{'verdict':'reject'}),('rev-a030101-tests',2,{'verdict':'approve'})]:
        p=tree/('documented-'+seat)/('attempt-'+str(attempt))/'result.json';p.parent.mkdir(parents=True);p.write_text(json.dumps({'conclusion':conclusion}))
    def run():return subprocess.run(['bash',entry,'verdicts','a030101'],cwd=host,env=env,capture_output=True)
    selected=run();assert (selected.stdout.decode(),selected.stderr,selected.returncode)==(expected,b'',0),selected
    profile=host/'Meta/research-seat-attempt/mise.toml';cfg=profile.read_bytes()
    old=call('gh','api','-H','Accept: application/vnd.github.raw+json','repos/the-omega-institute/trureturing/contents/Meta/research-seat-attempt/mise.toml?ref=cc5422d3c1ee2e7c10a0660847269b5c47b41b0f')
    profile.write_bytes(old)
    try:
        rejected=run();assert rejected.returncode==3 and b'usage: trureturing-seat-attempt' in rejected.stderr
    finally:profile.write_bytes(cfg)
    restored=run();assert (restored.stdout,restored.stderr,restored.returncode)==(selected.stdout,b'',0)
output.write_text(json.dumps(dict(head=c['head'],source=c['source'],archive=c['selected']['sha256'],withdrawn=rejected.returncode,restored=True))+'\n')
