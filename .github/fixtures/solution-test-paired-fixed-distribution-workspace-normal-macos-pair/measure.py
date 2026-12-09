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
    print(json.dumps(execute(root,out,tmp,command,revision,historical['source_sha'])),flush=True)

def execute(root,out,tmp,command,revision,expected_source,timeout_seconds=19800):
    guide=root/'docs/CONTRIBUTING.md'
    env=dict(os.environ,TMPDIR=str(tmp),TEST_RESULTS_DIRECTORY=str(out/'results'))
    for k in ('CI_DOTNET_PREPARED','CI_DOTNET_EVIDENCE_PREPARED','TEST_PROJECT','TEST_FILTER','MAKEFLAGS','MFLAGS'):
        env.pop(k,None)
    (out/'commands.sh').write_text(command+'\n')
    with (out/'stdout').open('wb') as stdout,(out/'stderr').open('wb') as stderr:
        start=time.monotonic()
        proc=subprocess.Popen(['/bin/bash','-c',command],cwd=root,env=env,stdout=stdout,stderr=stderr,start_new_session=True)
        expired=False
        try: exit_code=proc.wait(timeout=timeout_seconds)
        except subprocess.TimeoutExpired:
            expired=True
            from timeout_diagnostics import record
            record(out, proc.pid)
            os.killpg(proc.pid,signal.SIGKILL)
            exit_code=proc.wait()
    fixtures=list(tmp.glob('trureturing-solution.*'))
    fixture=fixtures[0] if len(fixtures)==1 else None
    def git(*args):
        if fixture is None or not (fixture/'.git').exists():
            return None
        row=subprocess.run(['git','-C',fixture,*args],capture_output=True,text=True)
        return row.stdout.strip() if row.returncode==0 else None
    def sha(path):
        return hashlib.sha256(path.read_bytes()).hexdigest() if path and path.is_file() else None
    indexed='--staged --worktree -- tools' in command
    source_tree=git('rev-parse','--verify',expected_source+':tools')
    private_tree=git('write-tree','--prefix=tools/') if indexed else None
    host_index=subprocess.check_output(['git','-C',root,'ls-files','--','tools'],text=True).strip()
    report={'indexed':indexed,'source_tree':source_tree,'private_tools_tree':private_tree,'host_index_tools':host_index,
            'revision':revision,'guide_sha256':sha(guide),'source':git('rev-parse','--verify','FETCH_HEAD^{commit}'),
            'fixture_head':git('rev-parse','--verify','HEAD'),'index_tools':None if indexed else git('ls-files','tools'),
            'host_has_tools':os.path.lexists(root/'tools'),'host_has_pin':os.path.lexists(root/'Meta/tools-release.json'),
            'fixture_has_pin':os.path.lexists(fixture/'Meta/tools-release.json') if fixture else None,
            'makefile':sha(fixture/'tools/Makefile' if fixture else None),'sln':sha(fixture/'tools/StrataLint.sln' if fixture else None),
            'exit':exit_code,'timed_out':expired,'seconds':round(time.monotonic()-start),
            'trx':sorted(str(p.relative_to(out)) for p in out.rglob('*.trx'))}
    (out/'result.json').write_text(json.dumps(report,indent=2)+'\n')
    if exit_code==0:
        assert report['source']==expected_source and report['fixture_head']==revision and host_index==''
        assert (source_tree and private_tree==source_tree) if indexed else report['index_tools']==''
        assert all(report[k] is False for k in ('host_has_tools','host_has_pin','fixture_has_pin'))
        assert report['makefile'] and report['sln']
    return report

if __name__=='__main__':main()
