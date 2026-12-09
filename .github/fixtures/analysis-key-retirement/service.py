"""Replay the analysis restore with authentic compiler bytes on the Actions service."""
import hashlib,io,json,os,subprocess,sys,tarfile
from pathlib import Path

here=Path(__file__).resolve().parent
out=Path(os.environ['RUNNER_TEMP'])/'analysis-keys'
info=json.loads((here/'shard.json').read_bytes())
module,=[x for x in info['paths'] if x.endswith('.olean')]
source=Path('.lake/build')/module
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
if sys.argv[1]=='stage':
    data=subprocess.check_output(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream',f"repos/the-omega-institute/trureturing/releases/assets/{info['asset']}"])
    assert hashlib.sha256(data).hexdigest()==info['sha256']
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        tar.extract(tar.getmember(module),'.lake/build',filter='data')
    (out/'compiled.json').write_text(json.dumps(dict(module=module,sha256=digest(source),bytes=source.stat().st_size)))
elif sys.argv[1]=='check':
    record=json.loads((out/'compiled.json').read_bytes())
    assert source.is_file() and digest(source)==record['sha256'] and source.stat().st_size==record['bytes']>0
    expected=json.loads((out/'retired/result.json').read_bytes())['cases']['selected-normal']['fields']
    assert os.environ['MATCH']==expected['project_key'] and os.environ['EXACT']=='true' and os.environ['PREFIX']==expected['project_key'] and not os.environ['MISS']
    assert 'STRATALINT_ACTIONS_CACHE_SEEDED=1' in (out/'restore.log').read_text().splitlines()
    (out/'service.json').write_text(json.dumps(dict(module=record,match=os.environ['MATCH'],prefix=os.environ['PREFIX'],exact=True,miss=True)))
else:
    assert sys.argv[1]=='refusal' and not source.exists()
    text=(out/'refusal.log').read_text()
    assert 'Actions seed is outside the selected partition' in text and 'STRATALINT_ACTIONS_CACHE_SEEDED=0' in text
