from observe_selection import bind_gate, verify_gate
"""Replay a new review seat among the previously delivered results of all four serial chains."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import tempfile
import tarfile
import shutil
import sys

area=Path(__file__).resolve().parent
from seat_replay import test_tools, released, install, select_profile, verify_runner
archive=area/'ordinary.tar.gz'
expected=json.loads((area/'inputs.json').read_text())[os.environ['SEAT_REPLAY_ARCHIVE']]['sha256']
def sha(data):return hashlib.sha256(data).hexdigest()
assert sha(archive.read_bytes())==expected
prefix='tools/scripts/agent/openproblem/'
rows=[]
with tempfile.TemporaryDirectory(dir=area) as src:
    with tarfile.open(archive) as tar:
        tar.extractall(src,members=[m for m in tar if m.name.startswith((prefix,'tools/scripts/agent/seat/'))],filter='data')
    base=Path(src)/prefix
    spec=importlib.util.spec_from_file_location('chain_fixture',base/'chains/selftest.py')
    fixture=importlib.util.module_from_spec(spec);spec.loader.exec_module(fixture)
    for chain in ('from-mirror','prep-and-chain','rework','stagea'):
        for level in ('success','missing_sentinel'):
            with tempfile.TemporaryDirectory(prefix='serial research ',dir=area) as tmp:
                work=Path(tmp).resolve()
                target,env=fixture.fixture(work,chain)
                shutil.copytree(base.parent/'seat',target.parent/'seat')
                shutil.copy2(base/'pipeline/seat-wait.sh',target/'pipeline/seat-wait.sh')
                tools=work/'bin'
                test_tools(tools)
                install(tools/'sleep','#!/bin/sh\nprintf "%s\\n" "$*" >> "$BRIEF_FIXTURE_ROOT/unexpected-sleep"\nexit 88\n',True)
                safety=(base/'templates/blocks/process-safety-block.md').read_bytes()
                install(work/'scratch/briefs/process-safety-block.md',safety)
                plug=work/'plugins';plug.mkdir();(plug/'1.0.0-beta.58').symlink_to(released('58'),target_is_directory=True)
                # Review the captured architecture role through the original public caller; serial siblings use the historical DONE path.
                role='architecture'
                names=fixture.expected(chain)
                selected,=[n for n in names if '-review-sample-'+role+'-' in n]
                index=names.index(selected)
                fresh='c'*24
                preset=work/'scratch/preset';preset.mkdir(exist_ok=True)
                for n,seat in enumerate(names):
                    if n==index:continue
                    verdict='approve'
                    if 'continue-' in seat or seat.endswith('-r1') and '-rework-' in seat: verdict='mirror-ready'
                    if '-implb-' in seat or seat.endswith('-r1b'): verdict='success'
                    flight='a'*24 if '-mirror-' in seat else f'{n+16:024x}'
                    file=work/'sshx'/flight/'attempt-10/result.json'
                    file.parent.mkdir(parents=True)
                    file.write_text(json.dumps({'conclusion':{'verdict':verdict,'pr_number':12345}})+'\n')
                    (preset/seat).write_text(f'DONE {file}\n')
                env.update(SSHX_PLUGIN_ROOT=str(plug),SEAT_REPLAY_ID=fresh,FAKE_MODE=level,FAKE_VERDICT='approve',
                           FULL_BUILD='0',DISPATCH_GATE_ROUNDS='1',OP_GATE_ROUNDS='1',OP_LOCK_ROUNDS='1',TMPDIR=str(work))
                select_profile(env,work/'repository',plug)
                bind_gate(env,work/'repository')
                proc=fixture.invoke(target,chain,work,env)
                code=0 if level=='success' else 1
                assert proc.returncode==code,(chain,level,proc.stdout,proc.stderr)
                branch=work/'sshx'/fresh/'attempt-1'
                state=json.loads((branch/'status.json').read_text())
                assert state['reason_code']==('COMPLETE' if code==0 else 'SENTINEL_MISSING')
                assert (branch/'completion.sentinel').is_file()==(code==0)
                assert not (work/'unexpected-sleep').exists()
                remaining=[s for s in names if (preset/s).exists()]
                assert remaining==([] if code==0 else names[index+1:])
                logs=work/'scratch/logs'
                # The role log name is the public seat without the user prefix.
                log=(logs/(selected.removeprefix('fixture-')+'.log')).read_text()
                verify_runner(log)
                verify_gate(work)
                assert f'FLIGHT {fresh} attempt=1' in log and f'RUNNER_EXIT={code}' in log and f'DISPATCH_EXIT={code}' in log
                brief=work/'scratch/briefs'/(selected.removeprefix('fixture-')+'.md')
                assert (branch/'brief.md').read_bytes().startswith(brief.read_bytes()+b'\n'+safety.replace(b'__FLIGHT__',fresh.encode()))
                rows.append(dict(chain=chain,mode=level,exit=proc.returncode,role=role,position=index+1,total=len(names),unconsumed=remaining,
                    reason=state['reason_code'],brief_sha256=sha(brief.read_bytes()),result_sha256=sha((branch/'result.json').read_bytes())))
                print(chain,level,proc.returncode,len(remaining),flush=True)
(area/'serial-new-seat.json').write_text(json.dumps(dict(archive_sha256=expected,runner='451eee00c3212a0f419dc4dc33d642735ec1b10c',runs=rows),indent=2)+'\n')
