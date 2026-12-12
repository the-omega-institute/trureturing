"""Run the documented operator command on this checked-out host and its pinned Mathlib."""
from pathlib import Path
from hashlib import sha256
import json
import os
import re
import shutil
import subprocess
import sys
import tomllib

host, output, fixture = (Path(v).resolve() for v in sys.argv[1:])
output.mkdir(exist_ok=True, parents=True)
profile = host / 'Meta/bindonly-probe/mise.toml'
plan = json.loads((fixture / 'binding.json').read_bytes())
assert sha256(profile.read_bytes()).hexdigest() == plan['profile']
assert subprocess.check_output(['git','-C',host,'rev-parse','HEAD'],text=True).strip() == plan['head']
document = (host/'CLAUDE.md').read_text()
command, = [s.split('\n```')[0] for s in document.split('```sh\n')[1:] if s.startswith('test -f "$worktree/Meta/bindonly-probe/mise.toml"')]
assert command.endswith('bindonly-probe "$statement"')
runtime='http:trureturing-compiled-judge-runtime'
selected='trureturing-compiled-judge-runtime'
version = tomllib.loads(profile.read_text())['tools'][runtime]['version']
assert version == plan['release']['tag'].removeprefix('compiled-judge-runtime-v')
env = dict(os.environ, MISE_TRUSTED_CONFIG_PATHS=str(host), LC_ALL='C')
subprocess.run(['mise','-C',profile.parent,'install',runtime],env=env,check=True)
subprocess.run(['make','install-tools'],cwd=host,env=env,check=True)
old = host/'tools/scripts/agent/bindonly-probe.sh'
assert old.is_file() and sha256(old.read_bytes()).hexdigest() == plan['original']
pinned = next(x['rev'] for x in json.loads((host/'lake-manifest.json').read_text())['packages'] if x['name']=='mathlib')
cases = [('closed','theorem bindOnly_closed {P : Prop} (h : P) : P',3,'status=closed',600),
         ('open','theorem bindOnly_open : False',0,'status=open',600),
         ('malformed','theorem bindOnly_malformed : NonexistentBindOnlyTarget',2,'reason=statement-did-not-elaborate',600),
         ('timeout','theorem bindOnly_timeout : False',0,'reason=timeout budget=1',1)]
def execute(label, mode, content, expected_exit, marker, budget):
    statement=output/(label+' statement.lean')
    statement.write_text(content+'\n')
    flight='accept-'+label
    if mode=='historical':
        args=['bash',old,host,statement,flight,str(budget)]
    else:
        args=['bash','-c',command+' "$1" "$2"','probe',flight,str(budget)]
    cp=subprocess.run(args,cwd=output,env=env|{'worktree':str(host),'statement':str(statement)},capture_output=True,text=True)
    prefix=output/(mode+'-'+label)
    prefix.with_suffix('.stdout').write_text(cp.stdout)
    prefix.with_suffix('.stderr').write_text(cp.stderr)
    line,=[r for r in cp.stdout.splitlines() if r.startswith('BINDONLY_PROBE ')]
    probe=host/'.lake/bindonly-probe'/('BindOnlyProbe_'+flight+'.lean')
    result={'exit':cp.returncode,'line':re.sub(r'seconds=[0-9]+','seconds=<elapsed>',line)}
    for suffix in ('','.ensure.log','.out'):
        src=Path(str(probe)+suffix)
        if src.is_file():
            shutil.copyfile(src,Path(str(prefix)+'.lean'+suffix))
    assert cp.returncode==expected_exit and marker in line,(mode,label,cp.returncode,line,cp.stderr[-1200:])
    assert probe.read_text()=='import Mathlib\n\n'+statement.read_text()+' := by\n  exact?\n'
    assert Path(str(probe)+'.ensure.log').is_file() and Path(str(probe)+'.out').is_file()
    result['probe_sha256']=sha256(probe.read_bytes()).hexdigest()
    return result
records={}
for label, source, code, marker, budget in cases:
    actual={}
    for mode in ('historical','selected'):
        actual[mode]=execute(label,mode,source,code,marker,budget)
    assert actual['selected']==actual['historical'],actual
    records[label]=actual
obtained=subprocess.check_output(['git','-C',host/'.lake/packages/mathlib','rev-parse','HEAD'],text=True).strip()
assert obtained==pinned
moved=profile.with_suffix('.withdrawn')
profile.rename(moved)
try:
    held=subprocess.run(['bash','-c',command],cwd=output,env=env|{'worktree':str(host),'statement':str(output/'closed statement.lean')},capture_output=True,text=True)
    assert held.returncode!=0 and 'BINDONLY_PROBE' not in held.stdout
    fallback=execute('closed','historical',*cases[0][1:])
    assert fallback==records['closed']['historical']
finally:
    moved.rename(profile)
restored=execute('closed','restored',*cases[0][1:])
assert restored==records['closed']['selected']
result={'head':plan['head'],'source':plan['release']['source'],'tag':plan['release']['tag'],'mathlib':pinned,'original':plan['original'],'cases':records,'withdrawn_exit':held.returncode,'restored':restored}
(output/'verified.json').write_text(json.dumps(result,indent=2)+'\n')

