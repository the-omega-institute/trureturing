"""Restore the first execution's original result layout and retain a digest for every member."""
from pathlib import Path,PurePosixPath
from hashlib import sha256
from io import BytesIO
from zipfile import ZipFile
import json
import os
import platform
import subprocess

config=json.loads(Path(__file__).with_name('first-output-binding.json').read_bytes())
system={'Darwin':'macos-26','Linux':'ubuntu-24.04-arm'}[platform.system()]
expected=config['platforms'][system]
raw=subprocess.check_output(['gh','api','--allow-escape-sequences','repos/the-omega-institute/trureturing/actions/artifacts/'+str(expected['artifact'])+'/zip'])
assert 'sha256:'+sha256(raw).hexdigest()==expected['digest']
out=Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations'
out.mkdir()
index={}
with ZipFile(BytesIO(raw)) as archive:
    for source in archive.namelist():
        if source.endswith('/'):continue
        parts=PurePosixPath(source).parts
        assert parts[0]=='with-support' and not any(c in ('..','.') for c in parts)
        dest=PurePosixPath(*parts[2:]) if parts[1]=='first-comparison' else PurePosixPath(source)
        assert dest.as_posix() not in index
        data=archive.read(source)
        path=out/dest; path.parent.mkdir(exist_ok=True,parents=True);path.write_bytes(data)
        index[dest.as_posix()]=dict(source=source,sha256=sha256(path.read_bytes()).hexdigest())
assert len(index)==expected['files']
assert json.loads((out/'accepted.json').read_bytes())['states']['selected']['tree']==config['trees'][0]
assert json.loads((out/'with-support/support-trees.json').read_bytes())['selected']==config['trees'][1]
(out/'first-output-members.json').write_text(json.dumps(dict(original=config['run'],digest=expected['digest'],files=index),indent=2))
