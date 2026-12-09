import json,os,re,subprocess,textwrap
from pathlib import Path
work=Path.cwd();cfg=json.loads(os.environ['BOOTSTRAP_INPUT']);mode=os.environ['BOOTSTRAP_MODE']
ref=cfg['head' if mode=='historical' else 'retired']
assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==ref
out=Path(os.environ['RUNNER_TEMP'])/'bootstrap-results';out.mkdir(exist_ok=True)
w=(work/'.github/workflows/ci-current.yml').read_text().split('  source:\n',1)[1].split('  current:\n',1)[0]
steps={p.splitlines()[0].removeprefix('id: ').removeprefix('name: '):p for p in w.split('      - ')[1:]}
def script(name):
 s=steps[name].split('        run: ',1)[1]
 return textwrap.dedent(s[2:]).rstrip() if s.startswith('|\n') else s.splitlines()[0]
env=os.environ|dict(CI_BASE=cfg['protected_base'],GITHUB_WORKSPACE=str(work),GITHUB_OUTPUT=str(out/'outputs'),STRATALINT_CI_COMPUTE_BUDGET=str(out/'budget'),CI_CHANGED_PATHS_FILE=str(Path(os.environ['RUNNER_TEMP'])/'changed-paths'),MISE_ACTIVATE_AGGRESSIVE='1')
rows={}
def run(k,cmd):
 p=subprocess.run(['bash','-euo','pipefail','-c',cmd],capture_output=True,env=env)
 (out/(k+'.stdout')).write_bytes(p.stdout);(out/(k+'.stderr')).write_bytes(p.stderr);rows[k]=p.returncode
 return p
if mode=='historical':assert run('installed',script('Install the pinned tools release')).returncode==0
else:assert not (work/'tools').exists() and not list((work/'build/tools-releases').glob('*.tar.gz'))
cl=Path(env['CI_CHANGED_PATHS_FILE']);cl.write_bytes(b'Meta/tools-release.json\0')
assert not run('select',script('Select the generation transport tests')).returncode
assert 'selected=true' in (out/'outputs').read_text()
env['GENERATION_TESTS']='true'
run('generation',script('Verify the changed generation transport'))
env['CI_BASE']=ref
with (work/'.editorconfig').open('ab') as f:f.write(b'\n'+b'# protected source comparison\n'*1002)
subprocess.run(['git','add','.editorconfig'],check=True)
subprocess.run(['git','-c','user.name=CI fixture','-c','user.email=fixture@localhost','commit','-qm','Exercise the existing line-limit check'],check=True)
cl.write_bytes(b'.editorconfig\0');(out/'outputs').write_text('')
assert not run('initial-budget','mise -C Meta/local-gate exec http:chrono-ci -- chrono-ci budget-seconds restore "$STRATALINT_CI_COMPUTE_BUDGET" 7200 7200.0').returncode
run('source-rejected',script('prefix'))
rows['outputs']=(out/'outputs').read_text().splitlines()
(out/'results.json').write_text(json.dumps(dict(mode=mode,head=cfg['head'],candidate=ref,rows=rows),indent=2)+'\n')
assert rows['source-rejected']==1 and 'source_status=rejected' in rows['outputs'] and 'continuation=false' in rows['outputs'],rows
assert rows['generation']==0,rows
