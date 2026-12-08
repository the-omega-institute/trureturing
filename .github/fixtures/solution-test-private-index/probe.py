"""Compare genuine impacted xUnit cases before and after indexing the selected source in a private test clone."""
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys
import xml.etree.ElementTree as ET

def git(root,*args):
    return subprocess.check_output(['git','-C',root,*args],text=True).strip()

def main():
    host=Path.cwd()
    observed=Path(os.environ['RUNNER_TEMP'])/'indexed-fixture'
    observed.mkdir()
    indexed=Path(os.environ['RUNNER_TEMP'])/'solution-indexed-checkouts'
    indexed.mkdir()
    env=dict(os.environ, TMPDIR=str(indexed))
    targets=json.loads(Path(__file__).with_name('target-tests.json').read_bytes())
    pin=json.loads((host/'Meta/tools-release.json').read_bytes())
    (host/'Meta/tools-release.json').unlink()
    assert not (host/'tools').exists()
    s=(host/'docs/CONTRIBUTING.md').read_text()
    section,=re.findall(r'(?ms)^### Test the full managed solution\n(.*?)(?=^### )',s)
    command,=re.findall(r'(?ms)^\x60\x60\x60sh\n(.*?)\n\x60\x60\x60$',section)
    prefix,tail=command.rsplit('  TEST_RESULTS_DIRECTORY=',1)
    assert 'make -C "$solution_checkout/tools" test' in tail
    (observed/'commands.sh').write_text(command+'\n')
    output=subprocess.check_output(['/bin/bash','-c',prefix+'  printf "%s\\n" "$solution_checkout"'],env=env,text=True)
    fixture=Path(output.strip())
    head=git(host,'rev-parse','HEAD')
    source=git(fixture,'rev-parse','FETCH_HEAD^{commit}')
    assert source==pin['source_sha'] and git(fixture,'rev-parse','HEAD')==head
    tree=git(fixture,'rev-parse',source+':tools')
    assert git(fixture,'write-tree','--prefix=tools/')==tree
    paths=[p for p in (fixture/'tools/tests').rglob('*.csproj') if '/obj/' not in str(p)]
    for mode in ('worktree','indexed'):
        stage=observed/mode;stage.mkdir()
        if mode=='worktree':
            # Remove only the private tools index entries. The selected source bytes stay in place.
            git(fixture,'rm','-qr','--cached','--','tools')
            assert git(fixture,'ls-files','tools')==''
        else:
            git(fixture,'restore','--source='+source,'--staged','--','tools')
            assert git(fixture,'write-tree','--prefix=tools/')==tree
        actual={}
        for owner in sorted({r['assembly'] for r in targets}):
            project,=[p for p in paths if p.stem.lower()+'.dll'==owner]
            selected=[r for r in targets if r['assembly']==owner]
            methods=sorted({r['display'].split('(')[0] for r in selected})
            out=stage/project.stem;out.mkdir()
            cmd=['dotnet','test',str(project),'-c','Release','-p:RestoreLockedMode=true','-nr:false','--filter',
                 '|'.join('FullyQualifiedName='+method for method in methods),'--logger','trx;LogFileName=tests.trx','--results-directory',str(out)]
            with (out/'stdout').open('wb') as stdout,(out/'stderr').open('wb') as stderr:
                code=subprocess.run(cmd,cwd=fixture,stdout=stdout,stderr=stderr).returncode
            artifact=out/'tests.trx'
            results={x.get('testId'):x.get('outcome') for x in ET.parse(artifact).findall('.//{*}UnitTestResult')}
            for target in selected:
                actual[target['id']]={'name':target['display'],'outcome':results[target['id']],'project':project.stem,'command_exit':code}
        receipt={'source':source,'root':head,'source_tree':tree,'index_tree':git(fixture,'write-tree','--prefix=tools/') if mode=='indexed' else None,
                 'host_index':git(host,'ls-files','tools'),'host_tools':(host/'tools').exists(),'tests':actual}
        (stage/'result.json').write_text(json.dumps(receipt,indent=2)+'\n')
        print(mode,[(t['name'].split('.')[-1],t['outcome']) for t in actual.values()],flush=True)

if __name__=='__main__':main()
