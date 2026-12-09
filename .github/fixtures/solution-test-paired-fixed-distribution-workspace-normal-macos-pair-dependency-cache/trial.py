"""Measure the archive and replacement separately against the same immutable host."""
from pathlib import Path
import hashlib
import json
import os
import re
import runpy
import signal
import subprocess
import sys
import time

def main(root,mode,head):
    root=Path(root)
    out=Path(os.environ['RUNNER_TEMP'])/'solution-guide'
    out.mkdir()
    origin=subprocess.check_output(['git','rev-parse','HEAD'],text=True,cwd=root).strip()
    assert origin==head
    pin=json.loads((root/'Meta/tools-release.json').read_text())
    (out/'installed-pin.json').write_text(json.dumps(pin,indent=2)+'\n')
    system={key:subprocess.check_output([key,'--version'],cwd=root,text=True).strip() for key in ('mise','lean','elan','lake','dotnet')}
    (out/'versions.json').write_text(json.dumps(system,indent=2)+'\n')
    if mode=='source':
        (root/'Meta/tools-release.json').unlink()
        guide=(root/'docs/CONTRIBUTING.md').read_text()
        block,=re.findall(r'(?ms)^### Test the full managed solution\n(.*?)(?=^### )',guide)
        command,=re.findall(r'(?ms)^\x60\x60\x60sh\n(.*?)\n\x60\x60\x60$',block)
        assert pin['source_sha'] in command and 'make -C "$solution_checkout/tools" test' in command
        tmp=Path(os.environ['RUNNER_TEMP'])/'solution-qualification-checkouts'
        tmp.mkdir()
        (out/'original-guide-command.sh').write_text(command+'\n')
        final='  TEST_RESULTS_DIRECTORY='
        assert command.count(final)==1
        line='  python3 "$RUNNER_TEMP/cache-fourier-inputs.py" "$solution_checkout" "$host_revision" "$tools_revision" &&\n'
        command=command.replace(final,line+final)
        examine=runpy.run_path(str(Path(__file__).with_name('measure.py')))
        examine['execute'](root,out,tmp,command,head,pin['source_sha'])
        return
    assert mode=='archive'
    assert not (root/'tools').exists()
    command=['make','install-tools']
    start=time.monotonic()
    with (out/'normal-install.stdout').open('wb') as stdout,(out/'normal-install.stderr').open('wb') as stderr:
        installed=subprocess.run(command,cwd=root,stdout=stdout,stderr=stderr)
    receipt={'command':command,'exit':installed.returncode,'seconds':time.monotonic()-start,
             'head':origin,'pin':pin,'platform':sys.platform}
    stamp=root/'tools/.release-sha256'
    if stamp.is_file():
        receipt['installed_sha256']=stamp.read_text().strip()
    (out/'normal-install.json').write_text(json.dumps(receipt,indent=2)+'\n')
    installed.check_returncode()
    assert receipt['installed_sha256']==pin['sha256']
    subprocess.run([sys.executable,Path(__file__).with_name('cache-fourier-inputs.py'),root,head,pin['source_sha']],check=True)
    env=dict(os.environ,TEST_RESULTS_DIRECTORY=str(out/'results'))
    for key in ('TEST_PROJECT','TEST_FILTER','CI_DOTNET_PREPARED','CI_DOTNET_EVIDENCE_PREPARED','MAKEFLAGS','MFLAGS'):
        env.pop(key,None)
    cmd=['make','-C','tools','test']
    (out/'commands.sh').write_text(' '.join(cmd)+'\n')
    for path in ('tools/Makefile','tools/StrataLint.sln','tools/scripts/dotnet-test.sh'):
        (out/Path(path).name).write_bytes((root/path).read_bytes())
    with (out/'stdout').open('wb') as stdout,(out/'stderr').open('wb') as stderr:
        started=time.monotonic()
        p=subprocess.Popen(cmd,cwd=root,env=env,stdout=stdout,stderr=stderr,start_new_session=True)
        timed_out=False
        try:code=p.wait(timeout=19800)
        except subprocess.TimeoutExpired:
            timed_out=True
            from timeout_diagnostics import record
            record(out, p.pid)
            os.killpg(p.pid,signal.SIGKILL)
            code=p.wait()
    record={'revision':head,'source':pin['source_sha'],'argv':cmd,'exit':code,'timed_out':timed_out,
            'seconds':round(time.monotonic()-started),'trx':sorted(str(x.relative_to(out)) for x in out.rglob('*.trx'))}
    (out/'result.json').write_text(json.dumps(record,indent=2)+'\n')

if __name__=='__main__': main(Path.cwd(),sys.argv[1],sys.argv[2])
