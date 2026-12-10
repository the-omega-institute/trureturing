"""Read the independently pinned guide and run the original research entry points on the selected tree."""
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import runpy
import subprocess
import tempfile

def run(*args, **kwargs):
    return subprocess.check_output(list(map(str, args)), **kwargs)

def read(path):
    return json.loads(path.read_bytes())

def write(path, item):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(item, indent=2) + '\n')

def source_tree(destination, revision):
    destination.mkdir()
    run('git','-C',destination,'init','-q')
    run('git','-C',destination,'remote','add','origin','https://github.com/the-omega-institute/trureturing-tools.git')
    run('git','-C',destination,'fetch','--quiet','--depth=1','--filter=blob:none','--no-tags','origin',revision)
    assert run('git','-C',destination,'rev-parse','FETCH_HEAD').decode().strip() == revision
    run('git','-C',destination,'checkout',revision,'--','tools/scripts/agent/openproblem')

def exercise(fixture, host, out, label):
    assertions = {}
    selected = read(fixture/'research.json')
    landing = selected['hosts']
    skill = (host/'skills/autonomous-research/SKILL.md').read_text()
    owner = landing['judgement-form']['pin']['manual']
    root = 'tools/scripts/agent/openproblem/'
    assert owner['url'] in skill and not (host/root).exists()
    docs = runpy.run_path(str(fixture/'judgement-form.py'))
    reference = selected['documents']
    original = docs['remote_file']
    package = landing['judgement-form']['pin']['release']
    for phase, revision in [('selected',owner['head']),('rollback',owner['base']),('restored',owner['head'])]:
        for filename in ('README.md','TARGET-GATES.md'):
            data = original(revision,root+filename)
            target = out/(label+'-guide')/phase/filename
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(data)
            assert sha256(data).hexdigest() == reference[phase][filename]
            if filename=='README.md':
                assert b'TARGET-GATES.md' in data
            if phase=='rollback':
                form = original(revision,docs['old_target'](root+filename,data))
            else:
                link, = re.findall(rb'\[[^\]]+\]\(([^)\s]*judgement-form-check-template\.md)\)', data)
                assert link.decode()==package['asset']
                form=run('curl','-fsSL',link.decode())
            assert sha256(form).hexdigest()==package['sha256']
            target.with_suffix('.form.md').write_bytes(form)
    assertions['read-research-guide']=2
    if label != 'selected':
        return assertions
    rev = run('git','-C',host,'rev-parse','HEAD').decode().strip()
    with tempfile.TemporaryDirectory() as scratch:
        temp = Path(scratch)
        for project,script in [('staged-preparation','stages.sh'),('review-preparation','review.sh'),('postb-readiness','postb3.sh')]:
            verifier = runpy.run_path(str(fixture/(project+'.py')))
            receipt = landing[project]
            pins = receipt['pin'] | {'joint':rev}
            pin = pins['manual']
            effective = pin['head'] if pin['url'] in skill else owner['head']
            assert (pin['url'] if effective==pin['head'] else owner['url']) in skill
            doc = original(effective,root+'README.md')
            assert script.encode() in doc
            active = temp/(project+'-active')
            source_tree(active,effective)
            entry = root+'briefgen/'+script
            assert (active/entry).read_bytes()==original(pin['head'],entry)
            selftest = subprocess.run(['/bin/bash',active/entry,'--selftest'],cwd=active,capture_output=True,
                                      env=os.environ|{'PYTHONDONTWRITEBYTECODE':'1'},timeout=180)
            raw = out/(label+'-'+project+'-selftest')
            raw.mkdir()
            (raw/'stdout').write_bytes(selftest.stdout)
            (raw/'stderr').write_bytes(selftest.stderr)
            local = selected['selftests'][script]['previous']
            assert selftest.returncode==local['exit']
            if selftest.returncode:
                assert b'templates/blocks/ci-gate-block.md: untargeted build instruction: make gate' in selftest.stderr
            else:
                assert selftest.stdout.decode()==local['stdout'] and not selftest.stderr
            target = out/(label+'-'+project)
            target.mkdir()
            if project=='postb-readiness':
                fixtures = temp/'postb-data'
                fixtures.mkdir()
                data = verifier['snapshots'](fixtures,pins)
                result = verifier['qualifier'](host,target,pins,'joint',data)
                assert len(result['normal']['briefs'])==6 and result['normal']['code']==0
            else:
                hist = temp/(project+'-history')
                source_tree(hist,pins['aggregate']['source_sha'])
                run('git','-C',hist,'remote','set-url','origin','https://github.com/the-omega-institute/trureturing.git')
                pins = pins | {'manual':pin | {'url':owner['url']}}
                result = verifier['qualifier'](host,target,pins,'joint',hist)
                assert result['rollback']['exit']==2 and result['restored']['exit']==0
            assert result['revision']==rev
            assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
            write(raw/'result.json',dict(exit=selftest.returncode,source=effective,sha256=sha256((active/entry).read_bytes()).hexdigest()))
    return assertions
