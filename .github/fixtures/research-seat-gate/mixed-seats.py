from observe_selection import bind_gate, verify_gate
"""Run the archived parallel post-B caller with two delivered seats plus a newly dispatched review."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile

area=Path(__file__).resolve().parent
from seat_replay import test_tools, released, install, select_profile, verify_runner
archive=area/'ordinary.tar.gz'
expected=json.loads((area/'inputs.json').read_text())[os.environ['SEAT_REPLAY_ARCHIVE']]['sha256']
def sha(raw):return hashlib.sha256(raw).hexdigest()
assert sha(archive.read_bytes())==expected
roles=['architecture','quality','tests']
prefix='tools/scripts/agent/openproblem/'
results=[]
with tempfile.TemporaryDirectory(dir=area) as extraction:
    with tarfile.open(archive) as tar:
        tar.extractall(extraction,members=[m for m in tar if m.name.startswith((prefix,'tools/scripts/agent/seat/'))],filter='data')
    source=Path(extraction)/prefix
    spec=importlib.util.spec_from_file_location('chain_fixture',source/'chains/selftest.py')
    fixture=importlib.util.module_from_spec(spec);spec.loader.exec_module(fixture)
    for new_role, mode, bad, expected_exit in [
        ('architecture','success',None,0),('quality','success',None,0),('tests','success',None,0),
        ('architecture','missing_sentinel','tests',13),('tests','missing_sentinel','architecture',1)]:
        with tempfile.TemporaryDirectory(prefix='new seat worktree ',dir=area) as tmp:
            work=Path(tmp).resolve()
            target,env=fixture.fixture(work,'postb-reviews')
            host=work/'repository'
            shutil.copytree(source.parent/'seat',target.parent/'seat')
            shutil.copy2(source/'pipeline/seat-wait.sh',target/'pipeline/seat-wait.sh')
            install(work/'scratch/briefs/process-safety-block.md',(source/'templates/blocks/process-safety-block.md').read_bytes())
            # Preserve the archived preparation boundary, feeding the actual three recorded research briefs.
            fixture_script=target/'briefgen/postb3.sh'
            old=fixture_script.read_text()
            files={role:area/'historical'/f'review-op-fuluo-{role}-r1.md' for role in roles}
            script='#!/bin/sh\nset -eu\n[ "$1" = sample ] && [ "$2" = 12345 ]\n'
            for role,file in files.items():
                script+='cp '+shlex.quote(str(file))+' "$OP_SCRATCH/briefs/review-sample-'+role+'-r1.md"\n'
            fixture.executable(fixture_script,script+"printf 'READY\\n'\n")
            tools=work/'bin'
            test_tools(tools)
            install(tools/'sleep','#!/bin/sh\nprintf "%s\\n" "$*" >> "$BRIEF_FIXTURE_ROOT/unexpected-sleep"\nexit 88\n',True)
            plugins=work/'plugins'
            plugins.mkdir()
            (plugins/'1.0.0-beta.58').symlink_to(released('58'),target_is_directory=True)
            fresh_id='c'*24
            env.update(SSHX_PLUGIN_ROOT=str(plugins),SEAT_REPLAY_ID=fresh_id,FAKE_MODE=mode,FAKE_VERDICT='approve',FULL_BUILD='0',
                       DISPATCH_GATE_ROUNDS='1',OP_GATE_ROUNDS='1',OP_LOCK_ROUNDS='1',TMPDIR=str(work))
            select_profile(env,host,plugins)
            bind_gate(env,host)
            preset=work/'scratch/preset'
            preset.mkdir(exist_ok=True)
            for n,role in enumerate(roles):
                if role==new_role:continue
                flight=str(n+1)*24
                location=work/'sshx'/flight/'attempt-10/result.json'
                location.parent.mkdir(parents=True)
                location.write_text(json.dumps({'conclusion':{} if role==bad else {'verdict':'approve'}})+'\n')
                (preset/f'fixture-review-sample-{role}-r1').write_text(f'DONE {location}\n')
            proc=fixture.invoke(target,'postb-reviews',work,env,['sample','12345',str(work/'tree')])
            logs={role:(work/'scratch/logs'/f'review-sample-{role}-r1.log').read_text() for role in roles}
            assert proc.returncode==expected_exit and f'CHAIN_EXIT={expected_exit}' in proc.stdout,(new_role,mode,proc.returncode,proc.stdout,proc.stderr,logs)
            assert not (work/'unexpected-sleep').exists() and not list(preset.iterdir()),logs
            flight=work/'sshx'/fresh_id/'attempt-1'
            state=json.loads((flight/'status.json').read_text())
            assert state['reason_code']==('COMPLETE' if mode=='success' else 'SENTINEL_MISSING')
            assert (flight/'completion.sentinel').is_file()==(mode=='success')
            assert (flight/'brief.md').read_bytes().startswith(files[new_role].read_bytes())
            assert f'FLIGHT {fresh_id} attempt=1' in logs[new_role] and 'GATE_WAIT' not in logs[new_role]
            verify_runner(logs[new_role])
            verify_gate(work)
            assert all('PRESET fixture-review-sample-'+r in logs[r] for r in roles if r!=new_role)
            results.append(dict(fresh=new_role,mode=mode,missing_preset_verdict=bad,exit=proc.returncode,
                gate_sleeps=0,runner_source='451eee00c3212a0f419dc4dc33d642735ec1b10c',terminal=state['status'],
                reason=state['reason_code'],input_sha256=sha(files[new_role].read_bytes()),raw_result_sha256=sha((flight/'result.json').read_bytes()),
                existing=[r for r in roles if r!=new_role]))
            print(new_role,mode,bad,proc.returncode,state['reason_code'],flush=True)
(area/'mixed-seats.json').write_text(json.dumps(dict(archive_sha256=expected,rows=results),indent=2)+'\n')
