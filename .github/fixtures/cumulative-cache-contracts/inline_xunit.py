"""Measure each named xUnit data row and retain its unmodified Make invocation and TRX."""
from hashlib import sha256
from pathlib import Path
from xml.etree import ElementTree as ET
import json
import os
import shutil
import re
import subprocess


def original_rows(xml, fact, names, outcome):
    tree = ET.fromstring(xml)
    cases = {}
    definitions = {d.get('id'): d.find('./{*}TestMethod') for d in tree.findall('.//{*}UnitTest')}
    for row in tree.findall('.//{*}UnitTestResult'):
        method=definitions[row.get('testId')]
        assert method.get('className')+'.'+method.get('name')==fact
        argument=re.fullmatch(re.escape(fact)+r'\(test: "(test_\w+)"(···)?\)',row.get('testName'))
        assert argument,row.get('testName')
        name,=[n for n in names if (n.startswith(argument[1]) if argument[2] else n==argument[1])]
        assert row.get('outcome')==outcome and name not in cases
        if outcome=='Failed':
            reason=row.findtext('./{*}Output/{*}ErrorInfo/{*}Message','')
            assert 'invalid choice' in reason,reason
        cases[name]=outcome
    counters,=tree.findall('.//{*}Counters')
    assert set(cases)==set(names) and counters.get('executed')==str(len(cases)) and counters.get(outcome.lower())==str(len(cases))
    return cases


def run(host,out,label,env,spec,good):
    dest=out/label
    dest.mkdir(parents=True)
    settings=env.copy()
    if spec['suite']=='build-lock' and (host/spec['driver']).is_file():
        profile=dest/'original-reg-interface'
        profile.mkdir()
        shutil.copy2(host/'.config/mise/conf.d/reg-interface.toml',profile)
        trusted=os.pathsep.join(filter(None,(settings.get('MISE_TRUSTED_CONFIG_PATHS'),str(profile))))
        settings.update(TRURETURING_REG_CONFIG_DIR=str(profile),MISE_TRUSTED_CONFIG_PATHS=trusted,MISE_QUIET='1',MISE_LOG_LEVEL='error')
    args=['make','-C','tools','test','TEST_PROJECT='+spec['project'],'TEST_FILTER=FullyQualifiedName='+spec['fact']]
    trial=subprocess.run(args,cwd=host,env=settings|{'TEST_RESULTS_DIRECTORY':str(dest)},capture_output=True)
    for channel in ('stdout','stderr'):
        (dest/channel).write_bytes(getattr(trial,channel))
    (dest/'command.json').write_text(json.dumps(dict(args=args,exit=trial.returncode),indent=2)+'\n')
    trx,=dest.rglob('*.trx')
    raw=trx.read_bytes()
    cases=original_rows(raw,spec['fact'],spec['names'],'Passed' if good else 'Failed')
    assert (trial.returncode==0)==good
    return dict(trx=str(trx.relative_to(out)),sha256=sha256(raw).hexdigest(),exit=trial.returncode,tests=cases)
