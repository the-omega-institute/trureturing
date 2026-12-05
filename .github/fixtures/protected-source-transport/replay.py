"""Read one real report through the protected current action with each host selection."""
from pathlib import Path
import hashlib,json,os,platform,shutil,subprocess

root=Path.cwd();out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay';out.mkdir(exist_ok=True)
c=json.loads(os.environ['REPORT_RESTORE_REFS']);env=os.environ.copy();env.pop('PYTHONPATH',None);env.update(GITHUB_EVENT_NAME='pull_request',GITHUB_JOB='current',INPUT_OPERATION='restore',STRATALINT_CACHE_WRITES='false');rows={}
selected='D5.S0.Conventions.TotalCode';selection=out/'selection.json';bad=out/'invalid.json';selection.write_text(json.dumps({'roots':[selected],'members':[selected]}));bad.write_text(json.dumps({'roots':[selected],'members':[]}))
def switch(ref):
 subprocess.run(['git','switch','--quiet','--detach',ref],check=True);assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==ref
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def observe(label,file=selection):
 cfg=(root/'.github/workflows/ci-current.yml').read_text().split('      - id: report_cache\n',1)[1].split('      - name: Restore published compiler',1)[0];assert '          operation: restore\n' in cfg
 facts=out/(label+'-facts.json');child=env|{'INPUT_REPORT-SELECTION':str(file),'STRATALINT_REPORT_FACT_SELECTION':str(facts)}
 if '          report-runtime-profile: Meta/pr-report-restore\n' in cfg:child['INPUT_REPORT-RUNTIME-PROFILE']='Meta/pr-report-restore'
 p=subprocess.run(['node','.github/actions/lean-report-cache/run.mjs'],env=child,capture_output=True,timeout=600);(out/(label+'.out')).write_bytes(p.stdout);(out/(label+'.err')).write_bytes(p.stderr);last=p.stdout.splitlines();stats=json.loads(last[-1]) if last and last[-1].startswith(b'{') else None
 row={'code':p.returncode,'stats':stats,'facts':sha(facts) if facts.exists() else None,'stdout':sha(out/(label+'.out')),'stderr':sha(out/(label+'.err'))};rows[label]=row;(out/'results.json').write_text(json.dumps({'platform':platform.system(),'refs':c,'rows':rows},indent=2)+'\n');return row,p.stderr
switch(c['cold']['historical']);assert not (root/'tools').exists()
with (out/'dependencies.log').open('wb') as log:
 subprocess.run(['mise','-C','Meta/elan-cache-key','exec','http:trureturing-dependency-cache','--','/usr/bin/env','-C',root,'trureturing-dependency-cache','restore','--repository',root,'--dependency-key','','--dependency-outcome','skipped'],check=True,stdout=log,stderr=subprocess.STDOUT);subprocess.run(['lake','-d','Reg','env','true'],check=True,stdout=log,stderr=subprocess.STDOUT)
row,error=observe('cold-original');assert row['code']==1 and b'lean_artifact_inventory' in error
switch(c['cold']['rollback']);row,error=observe('pin-rollback');assert row['code']==1 and b'Usage: trureturing-compiled-judge-runtime' in error
switch(c['cold']['candidate']);row,error=observe('invalid-cold',bad);assert row['code']==1 and b'invalid PR Report selection' in error
cold,err=observe('cold-candidate');assert cold['code']==0 and cold['stats']['requested']==1 and cold['stats']['report_roots']==1 and cold['facts'] and b'Early report lookup unavailable' not in err
assert not (root/'tools/.release-sha256').exists() and not list((root/'build/tools-releases').glob('*.tar.gz'))
(root/'tools').rename(out.parent/'selected-report-pinned-workspace')
switch(c['refs']['historical']);subprocess.run(['python3','-I','-B','.github/scripts/install-tools.py'],check=True)
old,error=observe('historical');assert (old['stats'],old['facts'])==(cold['stats'],cold['facts']) and b'Early report lookup unavailable' not in error
row,error=observe('invalid-historical',bad);assert row['code']==1 and b'invalid PR Report selection' in error
switch(c['refs']['candidate']);replayed,error=observe('historical-candidate');assert (replayed['stats'],replayed['facts'])==(old['stats'],old['facts'])
(out/'proof.json').write_text(json.dumps({'source':c['source'],'head':c['head'],'platform':platform.system(),'rows':rows},indent=2)+'\n')
