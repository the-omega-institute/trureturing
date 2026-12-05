"""Run the committed composite steps and Node action at a selected host revision."""
from pathlib import Path
import hashlib
import json
import os
import platform
import subprocess
import sys
import yaml

root=Path.cwd()
destination=Path(os.environ['RUNNER_TEMP'])/'supervisor-observations'
destination.mkdir(exist_ok=True)
def git(*args): return subprocess.check_output(['git', *args], text=True).strip()
def step(action, identity):
    cfg=yaml.safe_load((root/'.github/actions'/action/'action.yml').read_bytes())
    item=next(s for s in cfg['runs']['steps'] if s.get('id')==identity)
    return ['bash','-e','-o','pipefail','-c',item['run']]

scripts=Path(__file__).parent
results={'host':git('rev-parse','HEAD'),'system':platform.system(),
        'release':json.loads((root/'Meta/tools-release.json').read_bytes()) if (root/'Meta/tools-release.json').is_file() else None,'cases':{}}
def exercise(name,command,setup,expected_exit,expected_result,diagnostic):
    out=destination/(name+'.output');out.write_text('')
    env=os.environ|{'GITHUB_OUTPUT':str(out),'REGENERATE_REPORTS':'false',
         'STRATALINT_NATIVE_BATCH_MODULES':'1','STRATALINT_ACCEPT_COLD_BUILD':'1',
         'LEAN_LAYER_TARGETS':'D5.S0.Conventions.TotalCode','STAGE':'0'}|setup
    invocation=subprocess.run(command,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=150)
    evidence=destination/(name+'.log');evidence.write_bytes(invocation.stdout)
    report=dict(status=invocation.returncode,outputs=out.read_text().splitlines(),
                log=evidence.name,sha256=hashlib.sha256(invocation.stdout).hexdigest(),matched=diagnostic in invocation.stdout.decode(errors='replace'))
    results['cases'][name]=report
    (destination/'proof.json').write_text(json.dumps(results,indent=2)+'\n')
    print(name,report,flush=True)
    assert invocation.returncode==expected_exit and report['outputs']==expected_result and report['matched'],(report,invocation.stdout.decode(errors='replace')[-2500:])
cache=step('lean-cache-produce','build')
release=step('lean-cache-release-seed','cold_build')
checkpoint=['node','.github/actions/lean-compile-checkpoint/bootstrap.mjs']
exercise('producer-expired',cache,{'STRATALINT_CACHE_PRODUCER_DEADLINE_AT':'1'},2,['exit_code=2'],'PREFLIGHT_BUDGET_EXHAUSTED owner=outer-deadline')
exercise('release-invalid',release,{'STRATALINT_BUILD_TIMEOUT_SECONDS':'invalid'},2,[],'STRATALINT_BUILD_TIMEOUT_SECONDS must be 0..86400')
exercise('release-expired',release,{'PREFLIGHT_DEADLINE_AT':'1'},2,[],'PREFLIGHT_BUDGET_EXHAUSTED owner=outer-deadline')
exercise('release-budget',release,{'STRATALINT_BUILD_TIMEOUT_SECONDS':'1'},0,['checkpoint=true'],'wall-clock budget')
exercise('checkpoint-expired',checkpoint,{'PREFLIGHT_DEADLINE_AT':'1'},1,[],'layer compilation failed: 2')
if os.environ.get('SUPERVISOR_VERIFY_MODE','legacy')=='legacy':
    subprocess.run([sys.executable,scripts/'live-contract.py',destination/'process-proof.json',root,root,
                    'bash','tools/scripts/report/report-supervisor.sh'],check=True)
