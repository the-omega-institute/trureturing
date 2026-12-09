from pathlib import Path
import hashlib
import json
import os
import platform
import runpy
import subprocess

out = Path(os.environ['RUNNER_TEMP']) / 'service-results'
out.mkdir()
root = Path.cwd()
commit = subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
assert commit==os.environ['EXPECTED_RETIRED']
assert not subprocess.check_output(['git','status','--porcelain'])
assert not any((root/p).exists() for p in ['tools','build/tools-releases','Meta/tools-release.json'])
record={'retired':commit,'arch':platform.machine(),'calls':{}}
def save():
    (out/'result.json').write_text(json.dumps(record,indent=2)+'\n')
def run(label,argv):
    result=subprocess.run(argv,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=240)
    log=out/(label+'.log');log.write_bytes(result.stdout)
    row={'argv':argv,'exit':result.returncode,'timed_out':False,'sha256':hashlib.sha256(result.stdout).hexdigest()}
    record['calls'][label]=row
    print(label,result.returncode,result.stdout[-800:].decode(errors='replace'),flush=True)
    save()
    return row
probe=runpy.run_path(str(Path(__file__).with_name('worktree_service.py')))
save()
record['result']=probe['exercise'](run,out,observe_previous=False)
assert not subprocess.check_output(['git','diff','HEAD','--name-only'])
save()
