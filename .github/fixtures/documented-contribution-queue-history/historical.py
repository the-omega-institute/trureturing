from pathlib import Path
import argparse
import contextlib
import copy
import hashlib
import io
import json
import os
import runpy
import subprocess
import tempfile
import unittest
import sys
import platform

HERE=Path(__file__).resolve().parent
FAKE=r'''#!/usr/bin/env python3
import json, os, pathlib, sys
from urllib.parse import urlsplit,parse_qs
r=pathlib.Path(os.environ["QUEUE_TAPE"]); fs=r/"tape.json"; i=r/"offset"
idx=int(i.read_text() if i.exists() else '0')
tape=json.loads(fs.read_bytes()); args=sys.argv[1:]
assert args[:5]==["api","--hostname","github.com","--method","GET"], args
assert args[5:-1]==["-H","Accept: application/vnd.github+json","-H","X-GitHub-Api-Version: 2022-11-28","-H","Cache-Control: no-cache"]
query=urlsplit(args[-1]); params={k:v[0] for k,v in parse_qs(query.query).items()}
nonce=params.pop("_cq_observation")
assert len(nonce)==32 and all(c in "0123456789abcdef" for c in nonce)
with (r/"nonce-log").open("a") as f: f.write(nonce+"\n")
entry=tape[idx];assert query.path==entry["path"], (idx,query.path,entry["path"])
assert params==entry["params"], (idx,params,entry["params"])
i.write_text(str(idx+1))
if "fault" in entry:
 print("private diagnostics",file=sys.stderr);sys.exit(1)
print(json.dumps(entry["body"],ensure_ascii=True))
'''

def record(host):
    path=host/"tools/tests/StrataLint.ScriptTests/Fixtures/contribution_queue_contract.py"
    fixture=runpy.run_path(str(path))
    tests=fixture['QueueTests']; original=tests.scan; all_cases=[]
    def capture(self,**opts):
        fake=self.api; original_get=fake.get; observed=[]; scoped=opts.get("pr_number")
        def tapped(path,**params):
            entry={"path":path,"params":dict(params)}
            if ('/branches/' in path and '/rules/' in path) or path.endswith(('/members','/pulls','/issues','/status','/check-runs')):
                entry['params'].update(per_page="100",page="1")
            try:
                raw=original_get(path,**params)
                if path.endswith(('/check-runs','/status')):
                    key="statuses" if path.endswith('/status') else "check_runs"
                    entry["body"]={key:copy.deepcopy(raw),'total_count':len(raw)}
                else:entry["body"]=copy.deepcopy(raw)
                return raw
            except Exception:
                entry['fault']=True
                raise
            finally:observed.append(entry)
        try:
            fake.get=tapped
            return original(self,**opts)
        finally:
            fake.get=original_get
            all_cases.append({'name':self._testMethodName,'focused':scoped,'tape':observed})
    tests.scan=capture
    result=unittest.TextTestRunner(stream=io.StringIO()).run(unittest.defaultTestLoader.loadTestsFromTestCase(tests))
    assert result.wasSuccessful(),result
    return all_cases

def normalized(value):
    if isinstance(value,dict):
        return {k:normalized(v) if k not in ['started_at','completed_at','observed_at','validated_at'] else "<observation-time>" for k,v in value.items()}
    if isinstance(value,list):return [normalized(v) for v in value]
    return value


import json
import os
import subprocess
import tempfile

REPO = 'the-omega-institute/trureturing'
SCRIPT = 'tools/scripts/agent/contribution_queue.py'
CONTRACT = 'tools/tests/StrataLint.ScriptTests/Fixtures/contribution_queue_contract.py'


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def extended_cases(cases):
    import copy
    baseline = next(c for c in cases if c['name'] == 'test_owner_exemption_issue_separation_and_evidence')
    org = '/orgs/the-omega-institute/members'
    index = next(i for i, o in enumerate(baseline['tape']) if o['path'] == org)
    page = baseline['tape'][index]
    roster = [{'id': n, 'login':'actor-'+str(n)} for n in range(1, 101)]
    entries = [{**page, 'body':roster}, {**page, 'params':page['params']|{'page':'2'}, 'body':[roster[0]]}]
    duplicate = dict(name='duplicate_on_next_roster_page', focused=None, tape=copy.deepcopy(baseline['tape'][:index]) + entries)
    counted = copy.deepcopy(baseline)
    ci_index = next(i for i, o in enumerate(counted['tape']) if o['path'].endswith('/check-runs'))
    counted['name']='reported_check_count_exceeds_short_page'
    counted['tape']=counted['tape'][:ci_index+1]
    counted['tape'][-1]['body']['total_count'] += 1
    unicode_case=copy.deepcopy(baseline)
    unicode_case['name']='non_ascii_issue_titles_and_branch_protection_fingerprints'
    for observation in unicode_case['tape']:
        if observation['path'].endswith('/issues'):
            for issue in observation['body']:
                issue['title']='受理 🚦\u007f'
        if observation['path'].endswith('/protection'):
            observation['body']['display_name']='审查 🚦\u007f'
    return cases+[duplicate,counted,unicode_case]


def measure(command_for, cases, artifact, *, fake_source, normalize, extra_env=None, cwd=None):
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        fake = tmp/'gh'
        fake.write_text(fake_source)
        fake.chmod(0o755)
        env = os.environ | (extra_env or {})
        env.update(QUEUE_TAPE=str(tmp),PATH=str(tmp)+os.pathsep+env['PATH'])
        for case in cases:
            tape = case['tape']
            (tmp/'tape.json').write_bytes(canonical(tape))
            (tmp/'offset').unlink(missing_ok=True)
            (tmp/'nonce-log').unlink(missing_ok=True)
            command = command_for(case['focused'])
            run = subprocess.run(command,env=env,capture_output=True,cwd=cwd or tmp,timeout=300)
            try:
                payload=normalize(json.loads(run.stdout))
            except ValueError:
                raise ValueError((case['name'],list(map(str,command)),run.returncode,run.stderr.decode()[-1600:]))
            consumed = int((tmp/'offset').read_text())
            nonces=(tmp/'nonce-log').read_text().splitlines()
            assert len(nonces)==len(set(nonces))==consumed==len(tape), (case['name'],consumed,len(tape))
            rows.append(dict(name=case['name'],focused=case['focused'],requests=consumed,exit=run.returncode,snapshot=payload))
    artifact.write_bytes(canonical(rows)+b'\n')
    return rows

if __name__ == "__main__":
    command,workspace,dest=sys.argv[1:]
    assert command=="historical"
    host=Path(workspace).resolve();dest=Path(dest).resolve();dest.mkdir(exist_ok=True,parents=True)
    cases=extended_cases(record(host))
    (dest/"tapes.json").write_bytes(canonical(cases)+b"\n")
    old=lambda n:[sys.executable,"-B",host/SCRIPT]+(["--pr",str(n)] if n else [])
    raw=measure(old,cases,dest/"historical.json",fake_source=FAKE,normalize=normalized)
    assert len(raw)==53 and raw[-3]["snapshot"]["error"]["code"]=="pagination_changed" and raw[-2]["snapshot"]["error"]["code"]=="pagination_incomplete"
    pin=json.loads((host/"Meta/tools-release.json").read_bytes()); rev=subprocess.check_output(["git","-C",host,"rev-parse","HEAD"],text=True).strip()
    (dest/"manifest.json").write_bytes(canonical(dict(revision=rev,pin=pin,system=platform.system(),arch=platform.machine(),script=digest((host/SCRIPT).read_bytes()),contract=digest((host/CONTRACT).read_bytes()),tapes=digest((dest/"tapes.json").read_bytes()),historical=digest((dest/"historical.json").read_bytes()),cases=len(raw)))+b"\n")
