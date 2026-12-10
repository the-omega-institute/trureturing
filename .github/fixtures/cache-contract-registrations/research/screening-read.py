"""Reproduce four actual journal lookups from the immutable research guide's directory."""
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess
import sys

def exercise(subject,out,bindings):
    guide=(subject/'skills/autonomous-research/SKILL.md').read_text()
    link,=re.findall(r'\[the open-problem guide\]\((https://github\.com/the-omega-institute/trureturing-tools/blob/[0-9a-f]{40}/tools/scripts/agent/openproblem/README\.md)\)',guide)
    assert link==bindings['manual']
    selected=link.split('/blob/')[1].split('/',1)[0]
    assert selected==bindings['head']
    directory='tools/scripts/agent/openproblem/'
    assert not (subject/'tools').exists()
    def read(rev,filename):
        return subprocess.check_output(['gh','api','--allow-escape-sequences','-H','Accept: application/vnd.github.raw+json',
            'repos/the-omega-institute/trureturing-tools/contents/'+directory+filename+'?ref='+rev])
    for mode,revision in [('historical',bindings['legacy']),('selected',selected),('rollback',bindings['base']),('restored',selected)]:
        folder=out/mode
        folder.mkdir(parents=True)
        first=read(revision,'README.md')
        index=read(revision,'SCREENED-OUT.md')
        assert b'SCREENED-OUT.md' in first and b'SCREENED-OUT-R52.md' in index
        records=[]
        for doc,expected in bindings['files'].items():
            data=read(revision,doc);(folder/doc).write_bytes(data)
            assert len(data)==expected['bytes'] and sha256(data).hexdigest()==expected['sha256']
            for item in expected['cases']:
                assert doc in item['text']
                matched,=re.findall(item['pattern'],data.decode(),re.M)
                assert matched==item['line']
                records.append({'issue':item['issue'],'journal':doc,'reading':matched,'sha256':expected['sha256']})
        assert len(records)==4
        (folder/'readings.json').write_text(json.dumps(records,indent=2,ensure_ascii=False)+'\n')
    assert not (subject/directory).exists()
