"""Execute the exact recorded contributor-guide snippet in a clean host."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import time

def main():
    out=Path(os.environ['RUNNER_TEMP'])/'solution-guide'
    out.mkdir()
    root=Path.cwd()
    guide=root/'docs/CONTRIBUTING.md'
    spec=root/'docs/develop/spec/golden-ledger-repo-spec.md'
    text=guide.read_text()
    section,=re.findall(r'(?ms)^### Test the full managed solution\n(.*?)(?=^### )',text)
    command,=re.findall(r'(?ms)^```sh\n(.*?)\n```$',section)
    revision=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
    assert revision==sys.argv[1]
    assert 'make -C "$solution_checkout/tools" test' in command and 'TEST_FILTER' not in command and 'TEST_PROJECT' not in command
    assert spec.read_text().count('docs/CONTRIBUTING.md#test-the-full-managed-solution')==0 and '#test-the-full-managed-solution' in spec.read_text()
    assert not (root/'tools').exists()
    pin=root/'Meta/tools-release.json'
    historical=json.loads(pin.read_bytes())
    assert historical['source_sha'] in command
    pin.unlink()
    tmp=Path(os.environ['RUNNER_TEMP'])/'solution-qualification-checkouts'
    tmp.mkdir()
    env=dict(os.environ,TMPDIR=str(tmp),TEST_RESULTS_DIRECTORY=str(out/'results'))
    for k in ('CI_DOTNET_PREPARED','CI_DOTNET_EVIDENCE_PREPARED','TEST_PROJECT','TEST_FILTER','MAKEFLAGS','MFLAGS'):
        env.pop(k,None)
    (out/'commands.sh').write_text(command+'\n')
    with (out/'stdout').open('wb') as stdout,(out/'stderr').open('wb') as stderr:
        start=time.monotonic()
        proc=subprocess.Popen(['/bin/bash','-c',command],cwd=root,env=env,stdout=stdout,stderr=stderr,start_new_session=True)
        expired=False
        try: exit_code=proc.wait(timeout=3600)
        except subprocess.TimeoutExpired:
            expired=True
            os.killpg(proc.pid,signal.SIGKILL)
            exit_code=proc.wait()
    fixture,=tmp.glob('trureturing-solution.*')
    def git(*args):return subprocess.check_output(['git','-C',fixture,*args],text=True).strip()
    entry=fixture/'tools/Makefile'
    sln=fixture/'tools/StrataLint.sln'
    def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
    report={'revision':revision,'guide_sha256':sha(guide),'source':git('rev-parse','FETCH_HEAD^{commit}'),'fixture_head':git('rev-parse','HEAD'),
            'index_tools':git('ls-files','tools'),'host_has_tools':(root/'tools').exists(),'host_has_pin':pin.exists(),'fixture_has_pin':(fixture/'Meta/tools-release.json').exists(),
            'makefile':sha(entry),'sln':sha(sln),'exit':exit_code,'timed_out':expired,'seconds':round(time.monotonic()-start),
            'trx':sorted(str(p.relative_to(out)) for p in out.rglob('*.trx'))}
    assert report['source']==historical['source_sha'] and report['fixture_head']==revision and not report['index_tools']
    assert not any(report[k] for k in ['host_has_tools','host_has_pin','fixture_has_pin'])
    (out/'result.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)
if __name__=='__main__':main()
