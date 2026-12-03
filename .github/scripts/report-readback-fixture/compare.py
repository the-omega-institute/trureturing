import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

# Historical checkout, baseline and candidate release-workflow checkouts, and the published index.
host, baseline, candidate, fixture = [Path(arg).resolve() for arg in sys.argv[1:]]
stage = host / 'tools/scripts/worktree'
hook = Path(__file__).resolve().parent
index = json.loads(fixture.read_bytes())
sha = '269142c2989d66e36c3d7beda9b236e69f8013bc2c58a6b6259e198b92e15886'
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=host,text=True).strip() == index['source']
assert hashlib.sha256(fixture.read_bytes()).hexdigest() == sha
rows=[]
for mode in ('baseline','candidate','rollback'):
    release_workflow = baseline if mode == 'baseline' else candidate
    # Install the registered workflow transport into the historical checkout.
    subprocess.run(['bash', release_workflow / '.github/scripts/install-release-tools.sh', '--transport-only'],
                   cwd=host, check=True, stdout=sys.stderr)
    for case in ('fresh','reuse','truncated','altered','refused-event'):
        with tempfile.TemporaryDirectory() as temp:
            tmp=Path(temp)
            plan=dict(index, inherited=index['shards'])
            (tmp/'module-plan.json').write_text(json.dumps(plan))
            output=tmp/'output'
            io=tmp/'io.json'
            env={key:value for key,value in os.environ.items() if key in ('PATH','HOME','TMPDIR','LANG','USER')}
            env.update(GITHUB_WORKSPACE=str(host), INPUT_OPERATION='module-stage', INPUT_KIND='report',
                       RUNNER_TEMP=temp, GITHUB_OUTPUT=str(output), GITHUB_REPOSITORY='the-omega-institute/trureturing',
                       GITHUB_REF='refs/heads/dev', GITHUB_REF_PROTECTED='true',
                       GITHUB_EVENT_NAME='pull_request' if case=='refused-event' else 'workflow_run',
                       GITHUB_WORKFLOW_REF='the-omega-institute/trureturing/.github/workflows/report-release-publish.yml@refs/heads/dev',
                       GH_TOKEN='offline-replay', GITHUB_RUN_ID='1', GITHUB_RUN_ATTEMPT='1', STRATALINT_CACHE_WRITES='true',
                       MISE_CEILING_PATHS=str(candidate),
                       MISE_TRUSTED_CONFIG_PATHS=str(candidate / 'Meta/report-index-readback'),
                       PYTHONDONTWRITEBYTECODE='1', PYTHONPATH=os.pathsep.join([str(hook),str(stage)]),
                       REPORT_REPLAY_FILE=str(fixture), REPORT_REPLAY_CASE=case, REPORT_REPLAY_IO=str(io))
            for setting in ('MISE_DATA_DIR', 'XDG_DATA_HOME', 'XDG_CACHE_HOME'):
                if setting in os.environ:
                    env[setting] = os.environ[setting]
            if mode=='candidate':
                env['TRURETURING_REPORT_READBACK_ROOT']=str(candidate / 'Meta/report-index-readback')
            run=subprocess.run(['node','.github/actions/lean-cache-shards/run.mjs'],cwd=host,env=env,text=True,capture_output=True)
            passed=case in ('fresh','reuse')
            signals=dict(line.split('=',1) for line in output.read_text().splitlines()) if output.exists() else {}
            staged=tmp/'module-index.json'
            observations=json.loads(io.read_text()) if io.is_file() else None
            try:
                assert run.returncode == (0 if passed else 1)
                assert staged.exists() == passed
                if passed:
                    assert json.loads(staged.read_bytes())==index
                    assert observations['uploads']==int(case=='fresh') and len(observations['cache_writes'])==1
                    assert signals.get('report_sha256')==(None if mode=='baseline' else sha)
                    canonical = json.dumps(json.loads(staged.read_bytes()),sort_keys=True,separators=(',',':')).encode()
                    assert hashlib.sha256(canonical).hexdigest()==sha
                else:
                    assert 'report_sha256' not in signals and not (observations and observations['cache_writes'])
                    if case!='refused-event':
                        assert observations and observations['read_assets']
            except AssertionError:
                print(mode,case,run.returncode,observations,signals,run.stderr[-2500:],file=sys.stderr)
                raise
            rows.append(dict(mode=mode,case=case,exit=run.returncode,report_sha256=signals.get('report_sha256'),io=observations))
print(json.dumps(rows,indent=2))
