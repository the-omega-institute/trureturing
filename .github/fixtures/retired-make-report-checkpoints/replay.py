from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys

out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True)
def git(*args):
    return subprocess.check_output(['git',*args],text=True).strip()
def installed():
    files=sorted(str(p) for p in Path('tools').rglob('*') if p.is_file())
    return dict(pin=Path('Meta/tools-release.json').exists(),stamp=Path('tools/.release-sha256').exists(),
                archives=sorted(p.name for p in Path('build/tools-releases').glob('*.tar.gz')),
                generated_tools=len(files),files_sha256=hashlib.sha256(('\n'.join(files)+'\n').encode()).hexdigest())
"""Retain reports emitted by the actual Make process before its tempdir cleanup."""
import hashlib
import json
import os
import re
import shutil
from pathlib import Path


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def retain(line, scratch, destination):
    match = re.fullmatch(rb"SCOPED_LEAN_REPORT path=(.+) sha256=([0-9a-f]{64})", line.strip())
    if not match:
        return
    report = Path(os.fsdecode(match[1])).resolve(strict=True)
    if not report.is_relative_to(scratch) or report.name != "scoped-lean-report.json":
        raise ValueError(f"Unexpected scoped report location {report}")
    target = destination / report.parent.parent.name / report.parent.name
    target.mkdir(parents=True, exist_ok=True)
    for suffix in ("", ".sha256", ".provenance.json", ".input.attestation", ".materials.zip"):
        source = report.with_name(report.name + suffix)
        replica = target / source.name
        if not replica.exists():
            try:
                os.link(source, replica)
            except OSError:
                shutil.copy2(source, replica)
    body = target / report.name
    digest = sha(body)
    provenance = json.loads((target / (body.name + ".provenance.json")).read_bytes())
    attestation = dict(line.split("=", 1) for line in
                       (target / (body.name + ".input.attestation")).read_text().splitlines())
    if digest != match[2].decode() or digest != attestation["report_sha256"] or digest != provenance["report_sha256"]:
        raise ValueError(f"Report hashes disagree for {body}")
    roots = provenance["inputs"]["scope"]["roots"]
    plans = list(scratch.glob("*/plan.json"))
    for plan in plans:
        (target / (plan.parent.name + "-plan.json")).write_bytes(plan.read_bytes())
    receipt = {"report": digest, "input": attestation["input_sha256"], "roots": roots,
               "files": {path.name: path.stat().st_size for path in target.iterdir() if path.is_file()}}
    (target / "receipt.json").write_text(json.dumps(receipt, sort_keys=True) + "\n")
    print("SAVED_SCOPED_REPORT", digest, len(roots), flush=True)

scratch = (Path(os.environ["RUNNER_TEMP"]) / "make-run-tmp").resolve()
scratch.mkdir(exist_ok=True)
checkpoint_dir = Path(os.environ["RUNNER_TEMP"]) / "make-report-checkpoints"
def run(name,argv):
    with (out/(name+'.out')).open('wb') as stdout,(out/(name+'.err')).open('wb') as stderr:
        from concurrent.futures import ThreadPoolExecutor
        def copy(stream, dest):
            for line in stream:
                dest.write(line)
                dest.flush()
                if dest is stdout:
                    retain(line, scratch, checkpoint_dir)
                # The job log survives runner loss even when Actions cannot upload artifacts.
                print(line.decode(errors='replace').rstrip(), flush=True)
        with subprocess.Popen(argv,env=os.environ | {"TMPDIR":str(scratch)},stdout=subprocess.PIPE,stderr=subprocess.PIPE) as proc, ThreadPoolExecutor(2) as workers:
            logs=[workers.submit(copy,stream,dest) for stream,dest in [(proc.stdout,stdout),(proc.stderr,stderr)]]
            for log in logs: log.result()
            rc=proc.wait()
    return dict(argv=argv,exit=rc,after=installed())
def save(data):
    target=out/'results.json'
    target.write_text(json.dumps(data,indent=2)+'\n')
sha=git('rev-parse','HEAD')
assert sha==os.environ['TEST_HOST_CANDIDATE'] and git('diff','--name-only','HEAD^','HEAD')=='Meta/tools-release.json'
if sys.argv[1] in ('test','gate','default'):
    start=installed()
    assert not start['pin'] and not start['archives'] and not start['stamp'] and not start['generated_tools']
    observations=dict(head=sha,base=git('rev-parse','HEAD^'),start=start,
                      dependency_oleans=len(list(Path('.lake/packages/mathlib').rglob('*.olean'))),
                      project_oleans=len(list(Path('.lake/build').rglob('*.olean'))))
    assert observations['project_oleans']==json.loads((out/'donor.json').read_bytes())['installed_compiler_objects']
    observations['reg-prepare']=run('reg-prepare',['lake','-d','Reg','env','true'])
    save(observations)
    assert observations['reg-prepare']['exit']==0
    if sys.argv[1]=='gate':
        observations['gate-plan']=run('gate-plan',['make','gate-plan','BASE=HEAD^'])
        save(observations)
        observations['gate']=run('gate',['make','gate','BASE=HEAD^'])
        save(observations)
        sys.exit(observations['gate']['exit'])
    if sys.argv[1]=='default':
        assert git('rev-parse','origin/dev')==os.environ['ORDINARY_COMPARISON_BASE']
        observations['default_base']=git('rev-parse','origin/dev')

        def program_objects():
            tree=Path('.lake/build/lean-inspector')
            return {str(p.relative_to(tree)):hashlib.sha256(p.read_bytes()).hexdigest()
                    for p in tree.glob('*/lib/lean/**/*.olean') if p.is_file()}
        observations['before_programs']=program_objects()
        observations['test']=run('test',['make','test'])
        observations['after_programs']=program_objects()
        save(observations)
        sys.exit(observations['test']['exit'])
    for name,argv in [('gate-plan',['make','gate-plan','BASE=HEAD^']),('test',['make','test','BASE=HEAD'])]:
        observations[name]=run(name,argv)
        print(name,observations[name],flush=True)
        save(observations)
else:
    assert sys.argv[1]=='gate'
    observations=json.loads((out/'results.json').read_bytes())
    assert observations['head']==sha
    observations['gate']=run('gate',['make','gate','BASE=HEAD^'])
    observations['gate']['checks']=[json.loads(s[9:]) for s in (out/'gate.out').read_bytes().splitlines() if s.startswith(b'CI_CHECK ')]
    save(observations)
    sys.exit(max(observations[n]['exit'] for n in ('gate-plan','test','gate')))
