"""Exercise the compiler-unit invocation using the protected job's actual plan and original assignment."""
import gzip,base64,hashlib,json,os,re,shutil,subprocess,sys,tarfile,tomllib
from pathlib import Path
root=Path.cwd();temp=Path(os.environ['RUNNER_TEMP']);out=temp/'observations';out.mkdir(exist_ok=True);trace=temp/'trace-compiler';trace.mkdir(exist_ok=True)
mode=os.environ['CASE_MODE'];rev=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
cfg=json.loads(os.environ['CODE_HOST']); key=os.environ['UNIT']; test=os.environ['VARIANT']; action=root/'.github/actions/lean-cache-shards/run.mjs'
original_control=test=='prepared-original'
step=action.read_text().split('  if (units) {',1)[1].split('  } else {',1)[0];pure=step[step.index("    run(tool, 'compiler-units'") if original_control else step.index('    const root = process.cwd();'):].strip()
if original_control:
 assert pure=="run(tool, 'compiler-units', '--plan', plan, '--assignment', assignment, '--receipts', receipts, '--output', result);"
 declared=action.read_text().split("  const run = (script, ...args) => ",1)[1].split("\n",1)[0].strip()
 assert declared=="execFileSync('python3', ['-B', script, ...args], { env, stdio: 'inherit' });"
 module=root/'tools/scripts/worktree/lean_module_cache.py';assert module.is_file() and not (root/'Meta/tools-release.json').exists()
 projected=hashlib.file_digest(module.open('rb'),'sha256').hexdigest()
 (out/'prepared-projection.json').write_text(json.dumps(dict(shell='.github/actions/lean-compile-layer/prepare-dependencies.sh',module=str(module),sha256=projected))+'\n')
 pure="const tool='tools/scripts/worktree/lean_module_cache.py';\nconst run=(script,...args)=>"+declared+"\n"+pure
else:assert pure.count('execFileSync(')==1 and "'compiler-units', plan, assignment, receipts, result]" in pure
paths={name:str(temp/name) for name in ('module-plan.json','compiler-assignment.json','compiler-receipts.json')}; p=Path(paths['module-plan.json']);plan=json.loads(p.read_bytes())
assert plan['source']==os.environ['COMPILER_SOURCE'] and key in plan['compiler_dag']['units']
assert (root/'D5/S3/Analytic/DamascusViolationSetNesting.lean').read_bytes()==subprocess.check_output(['git','show',os.environ['COMPILER_SOURCE']+':D5/S3/Analytic/DamascusViolationSetNesting.lean'])
snapshot=None
if mode=='retired' and test!='withdrawn':
 from refresh_snapshot import regenerate
 snapshot=regenerate(root,plan,key,rev,out);p.write_text(json.dumps(plan))
job=json.loads(gzip.decompress(base64.b64decode(os.environ['COMPILER_BUNDLE'])))
batch=job['batches']['1'];assert batch=={'phase':'units','assignment':[key],'receipts':[]} and job['receipts']=={}
Path(paths['compiler-assignment.json']).write_text(json.dumps(batch['assignment']));Path(paths['compiler-receipts.json']).write_text('{}')
result=temp/'result.json';cli=temp/'assigned.cjs';cli.write_text('const {execFileSync}=require("node:child_process");\nconst [plan, assignment, receipts, result]=process.argv.slice(2);\nconst env=process.env;\n'+pure+'\n')
(trace/'sitecustomize.py').write_text('''import hashlib,json,os,shutil,sys
from pathlib import Path
def observe(frame,event,arg):
 if event=="call" and frame.f_code.co_name=="save" and frame.f_code.co_filename.endswith("/lean_module_remote.py") and "row" in frame.f_locals:
  data=frame.f_locals; path=Path(data["path"]); row=data["row"]; assert row["sha256"]==hashlib.file_digest(path.open("rb"),"sha256").hexdigest(); out=Path(os.environ["UNIT_OBSERVATIONS"]);shutil.copyfile(path,out/"compiled.tar.gz"); (out/"compiler-row.json").write_text(json.dumps(row,indent=2)+"\\n");sys.setprofile(None)
sys.setprofile(observe)
''')
dotnet=shutil.which('dotnet');realpy=shutil.which('python3')
(trace/'dotnet').write_text('#!'+realpy+'\nimport json,os,sys\nwith open(os.environ["UNIT_DOTNET"],"a") as f:f.write(json.dumps(sys.argv[1:])+"\\n")\nos.execv(os.environ["ACTUAL_DOTNET"],[os.environ["ACTUAL_DOTNET"],*sys.argv[1:]])\n')
(trace/'python3').write_text('#!/bin/bash\ncase " $* " in *"lean_module_cache.py compiler-units "*) export PYTHONPATH="$UNIT_TRACE_DIR${PYTHONPATH:+:$PYTHONPATH}";; esac\nexec "$REAL_PYTHON3" "$@"\n')
for name in ['dotnet','python3']:(trace/name).chmod(0o755)
env=os.environ|dict(PATH=str(trace)+':'+os.environ['PATH'],ACTUAL_DOTNET=dotnet,REAL_PYTHON3=realpy,UNIT_TRACE_DIR=str(trace),UNIT_OBSERVATIONS=str(out),UNIT_DOTNET=str(out/'worker.dotnet'),LEAN_MODULE_ACTIONS_CACHE='1')
assert env['GITHUB_REF']!='refs/heads/dev' and not env.get('STRATALINT_CACHE_WRITES')
cmd=['node',cli,*paths.values(),result];worker=subprocess.run(cmd,env=env,capture_output=True);(out/'worker.stdout').write_bytes(worker.stdout);(out/'worker.stderr').write_bytes(worker.stderr)
if test=='withdrawn':
 assert worker.returncode==2 or b'Usage: trureturing-compiled-judge-runtime' in worker.stderr,(worker.returncode,worker.stderr[-1100:])
 assert b'Usage: trureturing-compiled-judge-runtime' in worker.stderr and not (out/'compiler-row.json').exists()
 assert re.search(rb'\bstatus: 2,',worker.stderr) and worker.returncode==1
 rows=dict(mode=mode,variant=test,source=rev,exit=worker.returncode,cli_exit=2)
else:
 assert (out/'compiler-row.json').is_file(),(worker.returncode,worker.stderr[-2300:],worker.stdout[-600:])
 row=json.loads((out/'compiler-row.json').read_bytes());assert row['fingerprint']==key and row['members']==['D5.S3.Analytic.DamascusViolationSetNesting']
 with tarfile.open(out/'compiled.tar.gz') as tar:files={m.name:hashlib.sha256(tar.extractfile(m).read()).hexdigest() for m in tar if m.isfile()}
 assert any(name.endswith('.olean') for name in files)
 assert worker.returncode!=0 and b'protected' in worker.stderr.lower(),worker.stderr[-1500:]
 argv=[json.loads(line) for line in (out/'worker.dotnet').read_text().splitlines()]
 assert any(v[0]==env['STRATALINT_LEAN_PRODUCER_DLL'] and 'with-cache-reader' in v and any('DamascusViolationSetNesting' in a for a in v) for v in argv),argv
 rows=dict(mode=mode,variant=test,source=rev,exit=worker.returncode,publication='protected caller required',row=row,files=files,dotnet=argv,snapshot=snapshot)
(out/'complete.json').write_text(json.dumps(rows,indent=2)+'\n')
