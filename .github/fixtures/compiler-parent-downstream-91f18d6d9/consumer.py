"""Trace actual dotnet invocations from the source's dependency preparation script."""
import hashlib,json,os,shutil,subprocess,sys,tomllib
from pathlib import Path
root=Path.cwd();temp=Path(os.environ['RUNNER_TEMP']);out=temp/'observations';out.mkdir(exist_ok=True)
mode=os.environ['CASE_MODE'];dll=Path(os.environ['STRATALINT_LEAN_PRODUCER_DLL']);assert dll.is_file()
shim=temp/'dotnet-trace';shim.mkdir(exist_ok=True);exe=shutil.which('dotnet');path=shim/'dotnet'
path.write_text('#!/usr/bin/env python3\nimport json,os,sys\nwith open(os.environ["DOTNET_TRACE"],"a") as f:f.write(json.dumps(sys.argv[1:])+"\\n")\nos.execv(os.environ["TRACE_REAL_DOTNET"],[os.environ["TRACE_REAL_DOTNET"],*sys.argv[1:]])\n');path.chmod(0o755)
env=os.environ|{'PATH':str(shim)+':'+os.environ['PATH'],'TRACE_REAL_DOTNET':exe};rows={}
def case(name,selection,expect=None):
 trace=out/(name+'.dotnet');trace.touch();cmd=['bash','.github/actions/lean-compile-layer/prepare-dependencies.sh'];p=subprocess.run(cmd,env=env|{'DOTNET_TRACE':str(trace),'STRATALINT_LEAN_PRODUCER_DLL':str(selection)},capture_output=True)
 for suffix,raw in [('stdout',p.stdout),('stderr',p.stderr)]: (out/(name+'.'+suffix)).write_bytes(raw)
 argv=[json.loads(line) for line in trace.read_text().splitlines()];caches=[json.loads(l[11:]) for l in p.stdout.decode(errors='replace').splitlines() if l.startswith('LEAN_CACHE ')];rows[name]=dict(exit=p.returncode,argv=argv,selected=str(selection),cache=caches);(out/'cases.json').write_text(json.dumps(rows,indent=2)+'\n')
 if expect==0: assert p.returncode==0 and any(c.get('mathlib_olean_state')=='warm' and c.get('mathlib_missing_olean_files')==0 for c in caches),(p.returncode,p.stderr[-1400:])
 if expect==1:assert p.returncode!=0,(p.stdout[-1000:],p.stderr[-1000:])
 return argv
variant=env.get('READER_VARIANT')
if variant:
 if mode=='retired':
  pin=tomllib.loads((root/'Meta/lean-cache-ensure/mise.toml').read_text())['tools']['http:trureturing-compiled-judge-runtime']
  assert pin['version'] in dll.parts,(pin['version'],dll)
 elif variant in ('withdrawn','selector-withdrawn'):
  assert dll.is_relative_to(root/'tools/StrataLint.Lean/bin'),dll
 else:assert dll.is_relative_to(temp/'compiler-parent'),dll
actual_head=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip();assert actual_head==os.environ['REFERENCE_SOURCE']
original=case('selected',dll,0);assert original,rows
assert any(a[:2]==[str(dll),'ensure-cache'] for a in original),rows
bad=temp/'invalid-producer.dll';bad.write_bytes(b'invalid compiler assembly\n');case('invalid-selected',bad,1)
case('restored',dll,0)
rows['source']=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip();rows['mode']=mode;rows['variant']=variant;rows['prepared_script_sha256']=hashlib.sha256((root/'.github/actions/lean-compile-layer/prepare-dependencies.sh').read_bytes()).hexdigest();rows['pins']={k:hashlib.sha256((root/'reg-interface-workflow'/k/'mise.toml').read_bytes()).hexdigest() for k in ('Meta/compiler-producer','Meta/compiler-worker-selection','Meta/analysis-managed-lean-selector')};rows['sha256']=hashlib.file_digest(dll.open('rb'),'sha256').hexdigest();(out/'complete.json').write_text(json.dumps(rows,indent=2)+'\n')
