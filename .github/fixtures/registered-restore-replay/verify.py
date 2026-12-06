"""Restore an already issued 218 report from a separate runner into a clean historical checkout."""
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import zipfile

root = Path(os.environ['GITHUB_WORKSPACE'])
protocol = Path(__file__).resolve().parent
seed = root/'controller'
host = root/'historical'
expect = json.loads((protocol/'source.json').read_bytes())
original_run = os.environ['GITHUB_SHA']
prefix_file = seed/'.github/fixtures/benchmark-reference/physical.py'
source = prefix_file.read_text()
key = "step('Prepare shared compiler inputs and time the candidate report additions')"
assert source.count(key) == 1
prefix = source.split(key)[0]
# The source archive already contains the compiled report. This reader needs the
# writer's paired worktree and installed workspace for validating module keys.
dep = "dependency=controller/'Meta/publication-dependency-cache'"
if dep in prefix:
    prefix = prefix.split(dep,1)[0]
os.environ['GITHUB_SHA'] = expect['seed']
scope = {'__file__': str(prefix_file)}
exec(compile(prefix,str(prefix_file),'exec'),scope)
env, area, temp, out = (scope[k] for k in ['env','area','temp','out'])
workspace = Path(env['BENCHMARK_PREPARE_WORKSPACE'])
assert workspace.is_file() and not (host/'Meta/tools-release.json').exists()
env['TRURETURING_REG_CONFIG_DIR'] = str(seed/'.config/mise/conf.d')
os.environ['GITHUB_SHA'] = original_run

def sha(data):
    return hashlib.sha256(data).hexdigest()

def cmd(*args, **kwargs):
    return subprocess.check_output([str(x) for x in args],**kwargs)

archive = cmd('gh','api','--allow-escape-sequences',f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{expect['artifact']}/zip")
assert sha(archive)==expect['sha256']
with zipfile.ZipFile(io.BytesIO(archive)) as bundle:
    original=json.loads(bundle.read('comparison.json'))
    current=json.loads((area/'comparison.json').read_bytes())
    assert all(original[k]==v for k,v in current.items() if k!='paired_base')
    assert all(original[k]==current[k] for k in original if k!='paired_base')
    raw=bundle.read('paired-base.commit')
    base=cmd('git','hash-object','-w','-t','commit','--stdin',input=raw,cwd=host).decode().strip()
    assert base==original['paired_base']
    assert cmd('git','rev-parse',base+'^{tree}',cwd=host)==cmd('git','rev-parse',current['paired_base']+'^{tree}',cwd=host)
    assert cmd('git','rev-parse',base+'^1',cwd=host).decode().strip()==original['historical_base']
    for name in ('reference.json','remote/index.json','remote/report.tar.gz','remote.sha256','partial/index.json','partial/report.tar.gz','partial.sha256'):
        target=area/name
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(bundle.read(name))
    original_inputs=json.loads(bundle.read('reference/scoped-lean-report.json.provenance.json'))['inputs']
    (temp/'cross-original-inputs.json').write_text(json.dumps(original_inputs))
    (temp/'cross-materials.zip').write_bytes(bundle.read('reference/scoped-lean-report.json.materials.zip'))
    reference=json.loads(bundle.read('reference.json'))
    assert reference['outputs']['']==expect['report']
    for extension,digest in reference['outputs'].items():
        assert sha(bundle.read('reference/scoped-lean-report.json'+extension))==digest

cmd('git','read-tree','--reset','-u',original['paired_head_tree'],cwd=host)
assert cmd('git','write-tree',cwd=host).decode().strip()==original['paired_head_tree']
# Discover dependency sources from the checkout's own locked Lake manifest.
cmd('lake','resolve-deps',cwd=host,env=env)
assert cmd('git','diff','--','lake-manifest.json',cwd=host)==b''
evidence=dict(origin=expect,protocol=original_run,paired_base=base,paired_head=original['paired_head_tree'])
(out/'cross-run-origin.json').write_text(json.dumps(evidence,indent=2)+'\n')
print('ARCHIVED_SOURCE',json.dumps(evidence),flush=True)
scope.update(fixture=protocol,RESTORE_SOURCE=expect['release'],env=env)
scope['env']['GITHUB_SHA']=original_run
program=(protocol/'contract.py').read_text()
if expect.get('clean_release'):
    assert not (host/'tools/lean-inspector-interface').exists()
    exec(compile(program,str(protocol/'contract.py'),'exec'),scope)
    assert not (host/'tools/lean-inspector-interface').exists()
    raise SystemExit(0)
scope['env']['LEAN_CACHE_OBSERVE']='1'
try:
    exec(compile(program,str(protocol/'contract.py'),'exec'),scope)
except AssertionError:
    runner_env=scope['env']
    actual=Path(scope['binary']())
    log=scope['invoke']('remote','lake')
    (out/'observations.log').write_text(log.stderr)
    print('CACHE_REASONS', {reason:log.stderr.count(reason) for reason in ('missing-key','key-mismatch','input-mismatch','archive-unavailable','restore-failed','fetched','restored')},flush=True)
    keys=cmd('python3','-IB',protocol/'keys.py',actual,workspace,host,area/'remote/index.json',temp/'cross-original-inputs.json',env=runner_env)
    (out/'cross-run-keys.json').write_bytes(keys)
    diagnostics=json.loads(keys)
    print('AUTHENTICATED_KEYS',diagnostics['matched'],list(diagnostics['mismatches']),flush=True)
    assert diagnostics['matched']==215 and len(diagnostics['missing_inputs'])==7
    scope['reset']()
    # Reproduce the original seed writer's authenticated interface location from
    # the installed independent package. The archive supplies the digest for each file.
    legacy=Path('tools/lean-inspector-interface')
    bound=host/diagnostics['binding']['source_dir']
    copied={}
    for logical,item in diagnostics['missing_inputs'].items():
        relative=Path(logical).relative_to(legacy)
        assert '..' not in relative.parts and not relative.is_absolute() and item['observed'] is None
        src=bound/relative
        assert src.is_file() and not src.is_symlink() and sha(src.read_bytes())==item['expected']
        dst=host/legacy/relative
        dst.parent.mkdir(parents=True,exist_ok=True)
        assert not dst.exists()
        shutil.copyfile(src,dst)
        copied[logical]=item['expected']
    (out/'original-interface-files.json').write_text(json.dumps(copied,indent=2)+'\n')
    scope['env']['LEAN_CACHE_OBSERVE']='0'
    positive=program[program.index('outputs={}'):].replace('anchor_refusal=True,rollback_restored=True','anchor_refusal=True,rollback_restored=True,original_location=True,clean_matches=215')
    exec(compile(positive,str(protocol/'contract.py'),'exec'),scope)
