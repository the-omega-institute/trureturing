from hashlib import sha256
from pathlib import Path
import json,os,re,shutil,subprocess,sys,tarfile
import numpy,torch
p=Path(__file__).resolve().parent
binding=json.loads((p/'gpu5040_bind.json').read_bytes())
out=Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations';out.mkdir()
repo=Path.cwd();old=repo/'historical';assert subprocess.check_output(['git','-C',old,'rev-parse','HEAD'],text=True).strip()==binding['historical']
assert torch.__version__.split('+')[0]=='2.8.0' and numpy.__version__=='2.0.2'
folder='tools/scripts/agent/gpu5040'
ref='Evidence/D5/S3/Quantum/AnalyticD55Initializer.result.json'
assert sha256((old/ref).read_bytes()).hexdigest()==binding['evidence']
new=repo/'issued';(new/ref).parent.mkdir(parents=True);shutil.copyfile(old/ref,new/ref)
archive=out.parent/'gpu5040-tools.tar.gz'
with archive.open('wb') as f:
 subprocess.run(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream','repos/the-omega-institute/trureturing-tools/releases/assets/'+str(binding['asset'])],stdout=f,check=True)
assert sha256(archive.read_bytes()).hexdigest()==binding['archive']
with tarfile.open(archive) as bundle:
 for name,sha in binding['members'].items():
  blob=bundle.extractfile(folder+'/'+name).read();assert sha256(blob).hexdigest()==sha
  local=new/folder/name;local.parent.mkdir(parents=True,exist_ok=True);local.write_bytes(blob)
stages={}
for label,project in [('author',old),('issued',new)]:
 tool=project/folder
 assert ' -B -m unittest discover ' in (tool/'README.md').read_text() and '/smoke_test.py" ' in (tool/'README.md').read_text()
 env=os.environ|dict(XDG_STATE_HOME=str(out.parent/('gpu5040-private-'+label)))
 env.pop('GPU5040_RUN_MPS',None)
 runs={}
 for name,argv in [('discovery',[sys.executable,'-B','-m','unittest','discover','-s',str(tool),'-p','test_*.py','-v']),('smoke',[sys.executable,'-B',tool/'smoke_test.py'])]:
  r=subprocess.run(argv,cwd=project,capture_output=True,env=env,timeout=2000)
  (out/(label+'-'+name+'.stdout')).write_bytes(r.stdout);(out/(label+'-'+name+'.stderr')).write_bytes(r.stderr)
  print(label,name,r.returncode,flush=True);assert r.returncode==0,(r.stderr[-2000:],r.stdout[-500:])
  if name=='smoke':
   report=json.loads(r.stdout);assert report['mps']=='not requested' and report['cpu_tests']>0
   runs[name]=report
  else:
   body=r.stderr.decode()
   ids=re.findall(r'^(test_\w+) \(([^)]+)\).*? \.\.\. (ok|skipped[^\n]*)$',body,re.M)
   total=re.search(r'Ran (\d+) tests',body);assert total and len(ids)==int(total.group(1)),(len(ids),total.group(1))
   runs[name]=ids
 stages[label]=runs
assert stages['author']==stages['issued']
(out/'measured.json').write_text(json.dumps(dict(tests=stages,torch=torch.__version__,numpy=numpy.__version__,evidence=binding['evidence'],archive=binding['archive']),indent=2)+'\n')
