"""Run and authenticate the three original cache-publication facts through Make."""
import hashlib
import os
import subprocess
import xml.etree.ElementTree as ET

def digest(data):
    return hashlib.sha256(data).hexdigest()


def exercise(work, results, label, state, passed):
    folder=results/label
    folder.mkdir()
    environment=os.environ | dict(MISE_CEILING_PATHS=str(work.parent),MISE_TRUSTED_CONFIG_PATHS=str(work),
        MISE_DATA_DIR=str(state/'data'),MISE_CACHE_DIR=str(state/'cache'),MISE_STATE_DIR=str(state/'state'),
        PATH=str(work.parent/'bin')+os.pathsep+os.environ['PATH'],
        TEST_RESULTS_DIRECTORY=str(folder),PYTHONDONTWRITEBYTECODE='1',MISE_ACTIVATE_AGGRESSIVE='1')
    args=['make','-C','tools','test','TEST_PROJECT=tools/tests/StrataLint.Cache.Tests/StrataLint.Cache.Tests.csproj',
          'TEST_FILTER=FullyQualifiedName~StrataLint.Cache.Tests.LeanCachePublishTests']
    with (folder/'make.log').open('wb') as log:
        proc=subprocess.run(args,cwd=work,env=environment,stdout=log,stderr=subprocess.STDOUT)
    files=list(folder.rglob('*.trx'))
    if len(files)!=1:
        raise ValueError((label,proc.returncode,(folder/'make.log').read_text()[-1800:]))
    trx,=files
    verdicts=ET.parse(trx).findall('.//{*}UnitTestResult')
    facts={row.get('testName').split('.')[-1]: row.get('outcome') for row in verdicts}
    assert facts.keys()=={'PrPreparationActivatesOnlyForSourceHeadOrActualMerge','ActionsSeedsValidateRestoreAndSnapshotMaterial','ActionsInputPartitionUsesPinnedGenerationAndElanKey'}
    assert (proc.returncode==0)==passed and set(facts.values())=={'Passed' if passed else 'Failed'},(label,proc.returncode,facts)
    if not passed:
        assert all('checksum' in row.findtext('./{*}Output/{*}ErrorInfo/{*}Message',default='').lower() for row in verdicts)
    print(label,proc.returncode,facts,flush=True)
    return dict(exit=proc.returncode,facts=facts,trx_sha256=digest(trx.read_bytes()),make_sha256=digest((folder/'make.log').read_bytes()))


