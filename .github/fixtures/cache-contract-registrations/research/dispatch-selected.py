"""Run the research guide and historical operator against an actual live Codex process."""
import json
import os
import shlex
import subprocess
import sys
from hashlib import sha256

with TemporaryDirectory(prefix='research-occupancy-') as tmp:
    scratch=Path(tmp)
    facts=json.loads((fixture/'dispatch-inputs.json').read_bytes())
    command=facts['command']
    assert chr(96)+command+' LANE_DIRECTORY'+chr(96) in (host/'skills/autonomous-research/SKILL.md').read_text()
    assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
    old=scratch/'lane_free.sh';old.write_bytes((fixture/'dispatch-original.sh').read_bytes());old.chmod(0o755)
    assert sha256(old.read_bytes()).hexdigest()==facts['old_source']
    wrapper=scratch/'guide'
    wrapper.write_text('#!/bin/sh\ncd '+shlex.quote(str(host))+'\nexec '+command+' "$@"\n');wrapper.chmod(0o755)
    settings=env|{'MISE_'+part+'_DIR':str(scratch/part) for part in ('DATA','CACHE','STATE','CONFIG')}
    settings.update(MISE_YES='1',MISE_QUIET='1',MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent))
    result=subprocess.run([sys.executable,'-B',fixture/'dispatch-compare.py',wrapper,old,os.environ['DISPATCH_CODEX']],cwd=host,env=settings,capture_output=True)
    (out/'dispatch-reading.stdout').write_bytes(result.stdout);(out/'dispatch-reading.stderr').write_bytes(result.stderr)
    assert result.returncode==0,(result.stdout,result.stderr)
    cases=json.loads(result.stdout)
    assert {k:r['exit'] for k,r in cases.items()}==dict(free=0,busy=1,relative=1,alias=1,sibling=0,release=0,missing=65,usage=64)
    binary=Path(subprocess.check_output(['mise','-C',str(host/'Meta/lane-occupancy'),'which','--tool','http:trureturing-lane-occupancy','trureturing-lane-occupancy'],cwd=host,env=settings,text=True).strip())
    fingerprint=sha256(binary.read_bytes()).hexdigest()
    assert fingerprint in facts['release']['binaries'].values()
    (out/'dispatch-reading.json').write_text(json.dumps(dict(binary=fingerprint,states=cases)))
    assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
