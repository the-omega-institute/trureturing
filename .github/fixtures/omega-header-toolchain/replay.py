import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import yaml

host = Path.cwd()
env = dict(os.environ, GITHUB_WORKSPACE=str(host))
out = Path(env['RUNNER_TEMP']) / 'omega-header-toolchain'
out.mkdir()
manifest = Path(env['RUNNER_TEMP']) / 'changed-paths'
base = env['OMEGA_HEADER_BASE']
candidate = env['OMEGA_HEADER_CANDIDATE']
workflow = '.github/workflows/ci-current.yml'

def git(*args):
    return subprocess.check_output(['git', *args], text=True).strip()

def run_step(step, label, extra=None, check=True):
    logfile = out / label
    outputs = logfile.with_suffix('.out')
    path = logfile.with_suffix('.path')
    child = dict(env, GITHUB_OUTPUT=str(outputs), GITHUB_PATH=str(path), CI_EXPECTED_BASE=base, CI_BASE=base)
    child.update({k:v for k,v in step.get('env',{}).items() if '${{' not in v})
    child.update(extra or {})
    proc = subprocess.run(['bash','-e','-o','pipefail','-c',step['run']],env=child,capture_output=True)
    logfile.with_suffix('.stdout').write_bytes(proc.stdout)
    logfile.with_suffix('.stderr').write_bytes(proc.stderr)
    if check and proc.returncode:
        raise RuntimeError((label,proc.returncode,proc.stderr.decode()[-2000:]))
    values = dict(line.split('=',1) for line in outputs.read_text().splitlines()) if outputs.exists() else {}
    return proc,values,path.read_text().splitlines() if path.exists() else []

def id_step(steps, name):
    result, = (s for s in steps if s.get('id') == name)
    return result

assert git('rev-parse','HEAD') == candidate and git('rev-parse','HEAD^') == base
assert git('diff','--name-only',base,candidate) == workflow
jobs = yaml.safe_load((host/workflow).read_text())['jobs']
source = jobs['source']['steps']
reg_action, = (s for s in source if s.get('env',{}).get('MISE_OVERRIDE_CONFIG_FILENAMES') == 'reg-interface.toml')
assert reg_action['with']['working_directory'] == '.config/mise/conf.d'
assert reg_action['with']['version'] == '2026.11.12' and 'reg-interface.toml' in reg_action['if']
install, = (s for s in source if s.get('name') == 'Install the pinned tools release')
run_step(install, 'install')
pin=json.loads(Path('Meta/tools-release.json').read_text())
assert pin['sha256'] == (host/'tools/.release-sha256').read_text().strip()
archive=host/'build/tools-releases'/(pin['sha256']+'.tar.gz')
assert hashlib.file_digest(archive.open('rb'),'sha256').hexdigest()==pin['sha256']=='1cdec9523f4426119938343b2e53deff394a8c0ac8b5588df3c2aa5acbd1c784'
overrides=json.loads(Path('tools/lean-inspector-reg/.lake/package-overrides.json').read_text())
assert 'leanInspectorInterface' in [x['name'] for x in overrides['packages']]
inputs = ['.config/mise/conf.d/reg-interface.toml','.config/mise/conf.d/reg-workspace.toml','Reg/lakefile.toml','Reg/lake-manifest.json']
meta={'pin':pin,'base':base,'candidate':candidate,'platform':platform.platform(),'reg_action':reg_action,'overrides':overrides,'input_blobs':{k:git('rev-parse',base+':'+k) for k in [*inputs,'Meta/ci-units.json','.github/scripts/install-tools.py','.github/scripts/omega-consumer.py','Meta/analysis-toolchain/mise.toml']}}
(out/'installation.json').write_text(json.dumps(meta,indent=2)+'\n')
history='D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.lean'
result={}
for mode,sha in [('original',base),('candidate',candidate),('rollback',base)]:
    subprocess.run(['git','switch','--detach',sha],check=True)
    jobs=yaml.safe_load((host/workflow).read_text())['jobs']
    source=jobs['source']['steps']
    classify=id_step(source,'omega_headers')
    tool=id_step(source,'omega_toolchain')
    impact=id_step(source,'omega_impact')
    assert tool['if']=="${{ !cancelled() && steps.omega_headers.outputs.activation == 'headers' }}"
    assert impact['if']=="${{ !cancelled() && (steps.omega_headers.outputs.activation == 'skip' || steps.omega_toolchain.outcome == 'success') }}"
    assert jobs['source']['outputs']['hits']=="${{ steps.omega_impact.outputs.hits }}"
    assert "fromJSON(needs.source.outputs.hits || needs.detect.outputs.hits || '{}')['omega-consumer']" in jobs['omega-plan']['if']
    assert jobs['source']['if']=="fromJSON(needs.detect.outputs.hits || '{}').current"
    detect=id_step(jobs['detect']['steps'],'detect')
    rows=[]
    result[mode]=rows
    for i,case in enumerate([history,*inputs]):
        assert (host/case).is_file(),case
        manifest.write_bytes(case.encode()+b'\0')
        _,output,_=run_step(detect,mode+'-detect-'+str(i),{'GITHUB_EVENT_NAME':'push'})
        hits=json.loads(output['hits'])
        assert hits['omega-consumer'],(case,hits)
        _,output,_=run_step(classify,mode+'-activation-'+str(i))
        activation=output['activation']
        assert activation==('headers' if i==0 else 'run'),(case,activation)
        if i:
            rows.append({'input':case,'activation':activation,'initial_hits':hits,'source_selected':hits['current'],'toolchain':'skipped','impact':'skipped','omega_plan_uses_detect':hits['omega-consumer']})
            continue
        cfg=host/'lean-toolchain'
        content=cfg.read_bytes()
        for kind in ['valid','empty','missing']:
            try:
                if kind=='empty':cfg.write_bytes(b'')
                elif kind=='missing':cfg.unlink()
                p,_,paths=run_step(tool,mode+'-'+kind,check=False)
                lake=[line for line in p.stdout.decode().splitlines() if line.startswith('Lake version')]
                assert p.returncode==(0 if kind=='valid' else 1),(kind,p.returncode,p.stderr)
                if kind=='valid':assert len(paths)==len(lake)==1,(paths,lake)
                else:assert not paths and not lake,(paths,lake)
                rows.append({'input':case,'activation':activation,'initial_hits':hits,'source_selected':hits['current'],'case':kind,'exit':p.returncode,'paths':paths,'lake':lake})
            finally:
                if kind!='valid':cfg.write_bytes(content)
    (out/'reg-results.json').write_text(json.dumps(result,indent=2)+'\n')
assert result['original']==result['candidate']==result['rollback']
assert not git('status','--porcelain'),git('status','--porcelain')
print(json.dumps(result['candidate'],indent=2),flush=True)
