"""Read the production PR report-cache action using the original checkout, its retired tree and released support."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tomllib

host=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
refs=json.loads(os.environ['LEGACY_SEED_REFS'])
retired=refs['cold']['candidate']
original=refs['head']
assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==retired
assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
run_env=os.environ.copy()
run_env.pop('PYTHONPATH',None)
profile=host/'Meta/lean-cache-ensure/mise.toml'
tool='http:trureturing-compiled-judge-runtime'
version=tomllib.loads(profile.read_text())['tools'][tool]['version']
binary=Path(subprocess.check_output(['mise','-q','-C',profile.parent,'exec',tool,'--','sh','-ec','command -v trureturing-compiled-judge-runtime'],text=True,env=run_env|{'MISE_CONFIG_FILE':str(profile)}).strip()).resolve(strict=True)
support=binary.parent/'tools/scripts/worktree'
assert support.is_dir() and not support.is_relative_to(host)
workflow=(host/'.github/workflows/ci-current.yml').read_text().split('      - id: report_cache\n',1)[1].split('      - name: Restore published compiler',1)[0]
assert 'uses: ./.github/actions/lean-report-cache' in workflow and 'operation: restore' in workflow and 'report-selection:' in workflow
root='D5.S0.Conventions.TotalCode';selection=out/'selection.json';selection.write_text(json.dumps({'roots':[root],'members':[root]}));assert (host/'Formalization'/('D5/S0/Conventions/TotalCode.lean')).is_file() or (host/'D5/S0/Conventions/TotalCode.lean').is_file()
rows={}
def observe(label,env):
    facts=out/(label+'-facts.json')
    p=subprocess.run(['node','.github/actions/lean-report-cache/run.mjs'],env=env|{'INPUT_OPERATION':'restore','INPUT_REPORT-SELECTION':str(selection),'GITHUB_EVENT_NAME':'pull_request','GITHUB_JOB':'current','STRATALINT_CACHE_WRITES':'false','STRATALINT_REPORT_FACT_SELECTION':str(facts)},capture_output=True,timeout=600)
    (out/(label+'.out')).write_bytes(p.stdout);(out/(label+'.err')).write_bytes(p.stderr)
    rows[label]={'exit':p.returncode,'out':p.stdout.decode(errors='replace')[-990:],'err':p.stderr.decode(errors='replace')[-1400:]}
    if facts.exists():rows[label]['facts_sha256']=hashlib.sha256(facts.read_bytes()).hexdigest()
    (out/'entry-results.json').write_text(json.dumps({'refs':refs,'root':root,'runtime':version,'sha256':hashlib.sha256(binary.read_bytes()).hexdigest(),'platform':sys.platform,'rows':rows},indent=2)+'\n')
def prepare_checkout():
    with (out/('dependencies-'+subprocess.check_output(['git','rev-parse','--short','HEAD'],text=True).strip()+'.log')).open('wb') as log:
        subprocess.run(['mise','-C','Meta/elan-cache-key','exec','http:trureturing-dependency-cache','--','/usr/bin/env','-C',host,'trureturing-dependency-cache','restore','--repository',host,'--dependency-key','','--dependency-outcome','skipped'],check=True,stdout=log,stderr=subprocess.STDOUT)
        subprocess.run(['lake','-d','Reg','env','true'],check=True,stdout=log,stderr=subprocess.STDOUT)
prepare_checkout()
observe('retired',run_env)
observe('released',run_env|{'PYTHONPATH':str(support)})
subprocess.run(['git','switch','--detach',original],check=True)
subprocess.run(['python3','-I','-B','.github/scripts/install-tools.py'],check=True)
prepare_checkout()
observe('historical',run_env)
