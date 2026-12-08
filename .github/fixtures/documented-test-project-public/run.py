"""Exercise three independently downloaded public versions of the two project selections."""
from pathlib import Path
from xml.etree import ElementTree as ET
import hashlib
import json
import os
import platform
import subprocess
import sys
import tempfile

def sha(path):
    with path.open('rb') as stream:return hashlib.file_digest(stream,'sha256').hexdigest()

def results(folder):
    tests=[]
    for path in sorted(folder.rglob('*.trx')):
        tree=ET.parse(path)
        defs={n.get('id'):n.find('{*}TestMethod') for n in tree.findall('.//{*}UnitTest')}
        for result in tree.findall('.//{*}UnitTestResult'):
            owner=Path(defs[result.get('testId')].get('codeBase')).name
            tests.append([owner,result.get('testName'),result.get('outcome')])
    return sorted(tests)

def profile(record):
    lines=['# Source '+record['source'],'[tools."http:trureturing-admission"]','version = "'+record['tag'].split('-v',1)[1]+'"']
    for key, arch in [('linux-x64','linux-x86_64'),('linux-arm64','linux-aarch64'),('macos-arm64','macos-aarch64')]:
        name='trureturing-admission-'+arch+'.tar.gz'
        digest=record['files'][name]
        lines+=['','[tools."http:trureturing-admission".platforms.'+key+']',
                'url = "https://github.com/the-omega-institute/trureturing-harness-ci/releases/download/'+record['tag']+'/'+name+'"',
                'checksum = "sha256:'+digest+'"']
    return ('\n'.join(lines)+'\n').encode()

def exercise(config,output):
    out=Path(output).resolve();out.mkdir(exist_ok=True,parents=True)
    system=platform.system();machine=platform.machine()
    plat={('Darwin','arm64'):'macos-aarch64',('Linux','aarch64'):'linux-aarch64',('Linux','x86_64'):'linux-x86_64'}[system,machine]
    with tempfile.TemporaryDirectory() as temp:
        scratch=Path(temp)
        host=scratch/'host';host.mkdir()
        environment=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(scratch),MISE_CEILING_PATHS=str(scratch),
              MISE_DATA_DIR=str(scratch/'data'),MISE_CACHE_DIR=str(scratch/'cache'),MISE_STATE_DIR=str(scratch/'state'),
              MISE_CONFIG_DIR=str(scratch/'config'),MISE_YES='1',MISE_ACTIVATE_AGGRESSIVE='1',DOTNET_NOLOGO='1',DOTNET_CLI_TELEMETRY_OPTOUT='1')
        entry='http:trureturing-admission'
        process=['mise','--quiet','-C',host,'exec',entry,'--','/usr/bin/env','-C',host,'trureturing-admission','project-test']
        Project=lambda name:f'tools/tests/{name}/{name}.csproj'
        evidence='StrataLint.TestEvidence.Tests';engine='StrataLint.Engineering.Tests'
        choices=[('evidence',Project(evidence),[]),('engineering',Project(engine),[]),('filtered',Project(evidence),['--filter','FullyQualifiedName~RequiredIdentityCannotBeReplacedByTrxSelfReporting']),('no-match',Project(evidence),['--filter','FullyQualifiedName=Documented.Missing.Scenario']),('missing',Project('UnknownProject'),[])]
        rows={}
        for name,which in [('selected','current'),('rolled-back','prior'),('restored','current')]:
            (host/'mise.toml').write_bytes(profile(config[which]))
            cmd=['mise','--quiet','-C',host,'install',entry]
            subprocess.run(cmd,cwd=host,env=environment,check=True)
            actual=subprocess.check_output(['mise','--quiet','-C',host,'exec',entry,'--','/usr/bin/which','trureturing-admission'],cwd=host,env=environment,text=True).strip()
            raw_sha=sha(Path(actual).resolve())
            data={}
            for case,proj,extra in choices if name=='selected' else choices[:2]:
                folder=out/(name+'-'+case+'-trx')
                run=subprocess.run([*process,proj,*extra],cwd=host,env=environment|dict(TEST_RESULTS_DIRECTORY=str(folder)),capture_output=True)
                for suffix,raw in [('stdout',run.stdout),('stderr',run.stderr)]:(out/(name+'-'+case+'.'+suffix)).write_bytes(raw)
                tests=results(folder)
                expected=config['historical'][case]
                if name=='rolled-back':
                    assert run.returncode==2 and not tests,(name,case,run.stderr[-500:])
                else:
                    if expected['exit']==0:assert run.returncode==0
                    else:assert run.returncode==2,(case,run.stderr)
                    assert tests==sorted(expected['tests']),(case,len(tests),tests[:2],expected['tests'][:2])
                    for line in expected['evidence']:assert line.encode() in run.stdout+run.stderr
                data[case]=dict(argv=[proj,*extra],exit=run.returncode,tests=tests)
            rows[name]=dict(version=config[which]['tag'],profile=sha(host/'mise.toml'),binary=raw_sha,cases=data)
        assert rows['selected']['binary']==rows['restored']['binary']!=rows['rolled-back']['binary']
        assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
    proof=dict(platform=plat,versions=rows)
    (out/'result.json').write_text(json.dumps(proof,indent=2)+'\n')
    return proof
if __name__=='__main__':
    config=json.loads(Path(sys.argv[1]).read_bytes())
    print(exercise(config,sys.argv[2])['platform'])
