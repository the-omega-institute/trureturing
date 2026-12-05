"""Run the three actual xUnit entry points before, during and after sidecar adoption."""
from pathlib import Path
import hashlib
import http.server
import json
import os
import shutil
import subprocess
import tarfile
import tempfile
import threading
import xml.etree.ElementTree as ET

ROOT = Path.cwd()
FIXTURE = Path(__file__).resolve().parent
RESULTS = Path(os.environ['RESULT_DIR']).resolve()
RESULTS.mkdir(parents=True, exist_ok=True)
PROJECT = ROOT / 'tools/tests/StrataLint.Cache.Tests'
DRIVER = PROJECT / 'LeanCachePublishTests.cs'
CONFIG = ROOT / 'Meta/cache-publish-contracts/mise.toml'
SCRIPTS = ROOT / 'tools/tests/StrataLint.ScriptTests/Fixtures'
NAMES = ['pr_cache_contract', 'cache_snapshot_contract', 'cache_publication_contract', 'cache_fixture', 'lean_input_contract']
FACTS = ['PrPreparationActivatesOnlyForSourceHeadOrActualMerge','ActionsSeedsValidateRestoreAndSnapshotMaterial','ActionsInputPartitionUsesPinnedGenerationAndElanKey']
RELEASE = json.loads((FIXTURE / 'receipt.json').read_text())
NS = {'x':'http://microsoft.com/schemas/VisualStudio/TeamTest/2010'}
records = {}


def run(label, state, success):
    folder = RESULTS / label
    folder.mkdir()
    environment = os.environ | {
        'MISE_TRUSTED_CONFIG_PATHS':str(CONFIG.parent), 'MISE_CEILING_PATHS':str(CONFIG.parent.parent),
        'MISE_ACTIVATE_AGGRESSIVE':'1', 'MISE_DATA_DIR':str(state/'data'), 'MISE_CACHE_DIR':str(state/'cache'),
        'MISE_STATE_DIR':str(state/'state'), 'PYTHONDONTWRITEBYTECODE':'1',
    }
    command = ['dotnet','test',str(PROJECT/'StrataLint.Cache.Tests.csproj'),'--configuration','Release','-p:RestoreLockedMode=true',
               '--filter','FullyQualifiedName~StrataLint.Cache.Tests.LeanCachePublishTests','--logger','trx;LogFileName=tests.trx',
               '--results-directory',str(folder),'--verbosity','normal']
    with (folder/'console.log').open('wb') as out:
        result=subprocess.run(command,cwd=ROOT,env=environment,stdout=out,stderr=subprocess.STDOUT)
    tree = ET.parse(folder/'tests.trx')
    rows={r.get('testName').split('.')[-1]:r.get('outcome') for r in tree.findall('.//x:UnitTestResult',NS)}
    if set(rows)!=set(FACTS) or set(rows.values())!={'Passed' if success else 'Failed'} or (result.returncode==0)!=success:
        print((folder/'console.log').read_text()[-8000:]);raise ValueError((label,rows,result.returncode))
    if not success:
        errors=tree.findall('.//x:UnitTestResult/x:Output/x:ErrorInfo/x:Message',NS)
        assert len(errors)==3 and all('checksum' in (e.text or '').lower() for e in errors),[e.text for e in errors]
    records[label]=dict(exit=result.returncode,facts=rows)
    print(label,rows,flush=True)


def pin(url):
    return (f'# Source {RELEASE["sha"]}\n[tools."http:trureturing-cache-publish-contracts"]\n'
            f'version = "{RELEASE["tag"].removeprefix("cache-publish-contracts-v")}"\nurl = "{url}"\n'
            f'checksum = "sha256:{RELEASE["sha256"]}"\nstrip_components = 0\nbin_path = "bin"\n')


class Corrupt(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        self.send_response(200);self.end_headers();self.wfile.write(b'damaged release archive\n')
    def log_message(self,*args):
        pass


def main():
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        work=Path(tmp);good=work/'good';bad=work/'bad'
        original = DRIVER.read_bytes()
        run('original',good,True)
        CONFIG.parent.mkdir(exist_ok=True)
        CONFIG.write_text(pin(RELEASE['asset']))
        moved=[]
        try:
            for name in NAMES:
                p=SCRIPTS/(name+'.py');away=work/p.name;p.rename(away);moved.append((away,p))
            DRIVER.write_bytes((FIXTURE/'LeanCachePublishTests.cs').read_bytes())
            run('released',good,True)
            with http.server.ThreadingHTTPServer(('127.0.0.1',0),Corrupt) as server:
                thread=threading.Thread(target=server.serve_forever);thread.start()
                try:
                    CONFIG.write_text(pin(f'http://127.0.0.1:{server.server_port}/trureturing-cache-publish-contracts.tar.gz'))
                    run('damaged',bad,False)
                finally:
                    server.shutdown();thread.join()
            CONFIG.write_text(pin(RELEASE['asset']))
            run('restored_release',bad,True)
        finally:
            DRIVER.write_bytes(original)
            for away,installed in moved:away.rename(installed)
        # Reinstall from the authenticated prior release with the new component still pinned.
        archive = Path(os.environ['PREVIOUS_ARCHIVE'])
        pin_data = json.loads((ROOT/'Meta/tools-release.json').read_text())
        assert hashlib.sha256(archive.read_bytes()).hexdigest() == pin_data['sha256']
        (ROOT/'tools').rename(work/'previous-test-tree')
        with tarfile.open(archive) as tar:
            tar.extractall(ROOT,filter='data')
        run('old_tools_restored',good,True)
        (RESULTS/'checks.json').write_text(json.dumps(records,indent=2)+'\n')


if __name__=='__main__':
    main()
