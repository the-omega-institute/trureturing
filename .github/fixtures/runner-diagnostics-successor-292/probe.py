"""Exercise the reviewed RunnerDiagnosticsTests through the ordinary host Make and each published profile."""
from pathlib import Path
import base64,hashlib,json,os,platform,shutil,subprocess,tarfile,tomllib,xml.etree.ElementTree as ET

def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()
def main():
    fixture=Path(__file__).resolve().parent
    context=json.loads((fixture/'inputs.json').read_bytes())
    host=Path.cwd()
    out=Path(os.environ['RUNNER_TEMP'])/'diagnostic-results'
    out.mkdir()
    head=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
    assert head==context['host'] and not (host/'tools').exists()
    registry=host/'Meta/engineering-projects.json'
    assert sha(registry)==context['registry']
    package=fixture/'aggregate.tar.gz'
    assert sha(package)==context['package']
    with tarfile.open(package) as tar:
        assert len(tar.getmembers())==context['members']
        tar.extractall(host,filter='data')
    caller=host/context['caller']
    assert sha(caller)==context['caller_sha256'] and not (host/context['driver']).exists()
    profile=host/'Meta/cache-publish-contracts/mise.toml'
    profile.parent.mkdir(parents=True,exist_ok=True)
    env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_ACTIVATE_AGGRESSIVE':'1'}
    pool={}
    for name in ('selected','prior-support','withdrawn','restored'):
        target=out/name
        target.mkdir()
        step=context['profiles'][name]
        raw=base64.b64decode(step['data'],validate=True)
        profile.write_bytes(raw)
        assert sha(profile)==step['sha256']
        entry,=tomllib.loads(raw.decode())['tools'].values()
        assert entry['url']==step['asset'] and entry['checksum']=='sha256:'+step['asset_sha256']
        with (target/'install.log').open('wb') as logs:
            subprocess.run(['mise','-C',profile.parent,'install','http:trureturing-cache-publish-contracts'],cwd=host,env=env,stdout=logs,stderr=subprocess.STDOUT,check=True)
        command=['make','-C','tools','test','TEST_PROJECT='+context['project'],'TEST_FILTER=FullyQualifiedName='+context['method']]
        with (target/'make.log').open('wb') as logs:
            child=subprocess.run(command,cwd=host,env=env|{'TEST_RESULTS_DIRECTORY':str(target/'results')},stdout=logs,stderr=subprocess.STDOUT)
        sources=list((target/'results').rglob('*.trx'))
        assert len(sources)==1
        trx=sources[0]
        rows=ET.parse(trx).findall('.//{*}UnitTestResult')
        assert len(rows)==13 and {r.get('testId'):r.get('testName') for r in rows}==context['ids']
        negative=name=='withdrawn'
        assert all(r.get('outcome')==('Failed' if negative else 'Passed') for r in rows)
        if negative:
            for r in rows:
                text=r.findtext('./{*}Output/{*}ErrorInfo/{*}Message','')
                assert 'runner-diagnostics' in text and 'invalid choice' in text
        assert (child.returncode==0)==(not negative) and sha(caller)==context['caller_sha256']
        pool[name]=dict(exit=child.returncode,command=command,trx=str(trx.relative_to(out)),trx_sha256=sha(trx),log_sha256=sha(target/'make.log'),profile=step['sha256'],asset=step['asset_sha256'])
    result=dict(head=head,system=platform.system(),machine=platform.machine(),package=sha(package),registry=sha(registry),caller=sha(caller),cases=pool)
    (out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()
