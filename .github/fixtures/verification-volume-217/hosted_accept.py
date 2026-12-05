"""Check real installer outcomes and the selected Release recovery in both migration states."""
from pathlib import Path
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile

materials=Path(sys.argv[1]).resolve()
kit=Path(sys.argv[2]).resolve()
out=Path(sys.argv[3]).resolve()
out.mkdir(exist_ok=True)
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
identity=json.loads((materials/'source.json').read_bytes())
step="      - name: Install the pinned tools release\n        run: python3 .github/scripts/install-tools.py\n"
observed={}
for lane in ('fixed','ordinary'):
    directory=materials/lane
    installer=directory/'install-tools.py'
    pin=json.loads((directory/'tools-release.json').read_bytes())
    assert digest(installer)==identity[lane]['installer']
    before=(directory/'original.yml').read_text()
    after=(directory/'selected.yml').read_text()
    assert before.replace(step,'',1)!=before
    def inspect(text):
        return text.split('  indexed-consumer:\n')[1].split('\n  cache-shards:')[0]
    assert inspect(before).count(step)==1 and after==before.replace(inspect(before),inspect(before).replace(step,''),1)
    rows={}
    for label,workflow,locked in [('original',before,True),('prior-retired',before,False),('selected',after,False),('withdrawn',before,False),('restored',after,False)]:
        folder=out/(lane+'-'+label)
        folder.mkdir()
        with tempfile.TemporaryDirectory(dir=folder) as t:
            host=Path(t)
            dest=host/'.github/scripts/install-tools.py'
            if locked:
                src=identity[lane]['baseline']
                paths=['.config/mise/conf.d/reg-interface.toml','.config/mise/conf.d/reg-workspace.toml',
                       'Meta/analysis-toolchain/mise.toml','lean-toolchain','lakefile.toml','lake-manifest.json',
                       'Reg/lakefile.toml','Reg/lake-manifest.json','.github/scripts/install-tools.py','Meta/tools-release.json']
                def git(*args,**kw):
                    return subprocess.run(['git','-C',host,*args],check=True,**kw)
                git('init','--quiet')
                git('remote','add','origin','https://github.com/the-omega-institute/trureturing.git')
                git('config','remote.origin.promisor','true')
                git('config','remote.origin.partialclonefilter','blob:none')
                git('sparse-checkout','init','--no-cone')
                git('sparse-checkout','set','--no-cone','--stdin',input=('\n'.join('/'+v for v in paths)+'\n').encode())
                git('fetch','--quiet','--filter=blob:none','--no-tags','--depth=1','origin',src)
                git('checkout','--quiet','--detach',src)
                assert git('rev-parse','HEAD',capture_output=True).stdout.decode().strip()==src
                assert dest.read_bytes()==installer.read_bytes() and (host/'Meta/tools-release.json').read_bytes()==(directory/'tools-release.json').read_bytes()
            else:
                dest.parent.mkdir(parents=True)
                shutil.copy2(installer,dest)
            manifest=host/'.lake/build/prior-marker'
            manifest.parent.mkdir(parents=True)
            manifest.write_bytes(b'existing compiler cache\n')
            if step in inspect(workflow):
                result=subprocess.run([sys.executable,str(dest)],cwd=host,capture_output=True,text=True,env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(host)))
                (folder/'installer.stdout').write_text(result.stdout)
                (folder/'installer.stderr').write_text(result.stderr)
                if locked:
                    assert result.returncode==0,result.stderr
                    assert (host/'tools/.release-sha256').read_text().strip()==pin['sha256']
                else:
                    assert result.returncode==1 and 'Meta/tools-release.json' in result.stderr,result.stderr
                installer_status=result.returncode
            else:
                installer_status=None
            assert manifest.read_bytes()==b'existing compiler cache\n' and (host/'tools').exists()==locked
            rows[label]={'installer_status':installer_status,'present':locked,'workflow':hashlib.sha256(workflow.encode()).hexdigest()}
            if installer_status==1:
                rows[label]['blocked_before_restore']=True
                continue
            workflow_file=directory/('original.yml' if label=='original' else 'selected.yml')
            subprocess.run([sys.executable,'-B',materials/'replay_restore.py',kit,workflow_file,folder/'products'],check=True)
            value=json.loads((folder/'products/lake-replay.json').read_bytes())
            rows[label].update(hashes=value['hashes'],readbacks=value['readbacks'],executable=value['executable_sha256']['217'],
                               archive=value['inputs'][-1]['checksum'],workflow_hash=(folder/'products/workflow-sha256').read_text().strip())
    assert rows['selected']['hashes']==rows['restored']['hashes']==rows['original']['hashes']
    assert rows['withdrawn']==rows['prior-retired']
    observed[lane]=rows
artifact={'identity':identity,'platform':platform.machine(),'results':observed,
          'controller':os.environ.get('GITHUB_SHA',''),'workflow':os.environ.get('GITHUB_WORKFLOW_SHA','')}
(out/'accepted.json').write_text(json.dumps(artifact,indent=2)+'\n')
