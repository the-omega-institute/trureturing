"""Compare actual resumed seats at the launch boundary, retaining first-attempt copy semantics."""
from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys,tempfile
from select_recovery import select,entry
a=Path(__file__).resolve().parent;r=a.parent
pin=json.loads((a/'aggregate.json').read_bytes()) if (a/'aggregate.json').is_file() else {}
def blob(path):return subprocess.check_output(['git','-C',r/'documented-seat-brief/tools-source','show',pin['source_sha']+':'+path])
def digest(data):return hashlib.sha256(data).hexdigest()
def put(p,b,x=False):
 p.parent.mkdir(parents=True,exist_ok=True)
 p.write_bytes(b.encode() if isinstance(b,str) else b)
 if x:p.chmod(0o755)
def prepare(host,helpers,seed=True):
 if seed:
  lib='tools/scripts/agent/seat/sshx-runner-lib.sh'
  put(host/lib,blob(lib))
 for name,text in {
    'date':'if [ "$*" = "-u +%FT%TZ" ]; then echo 2026-09-06T12:13:14Z; else exec /bin/date "$@"; fi',
    'top':"echo 'CPU usage: 1.00% user, 1.00% sys, 98.00% idle'",
    'pgrep':'exit 1','curl':"printf 401",'codex':'cat >/dev/null; echo OK',
    'sleep':'touch "$OUTPUT_ROOT/sleep-attempted"; exit 125',
 }.items():put(helpers/name,'#!/bin/sh\n'+text+'\n',True)
 put(helpers/'capture', '#!/bin/sh\ncat > "$OUTPUT_ROOT/delivered.md"\nprintf "%s\\n" "$@" > "$OUTPUT_ROOT/args"\nexit "${CARRIER_RC:-0}"\n',True)
def case_run(host,helpers,work,fixture,phase,env,phase_dir):
 inputs={n:(fixture/n).read_bytes() for n in ('architecture.md','quality.md','tests.md')}
 cases=[(n,'2','f'*24,bytes_,True,'review',0) for n,bytes_ in inputs.items()]
 cases += [('raw','02','opaque~flight',b'\x00\xff\r\nbody',True,'implementation',0),('empty','3','empty',b'',True,'review',0),('first','1','flight',b'\xef\xbb\xbffirst\r\n',True,'implementation',0),
 ('nonsuffix','2','x',b'no-suffix',True,'review',0),('carrier-fail','2','f'*24,b'old body',True,'review',7),
 ('missing-input','2','flight',None,True,'review',0),('missing-tree','2','flight',b'input',False,'implementation',0)]
 rows={}
 for name,att,flight,body,present,stage,rc in cases:
  rec=phase_dir/name;rec.mkdir(parents=True)
  source=work/(name+('' if name=='nonsuffix' else '.md'))
  if body is not None:put(source,body)
  tree=work/('work tree 有' if present else 'missing-tree-dir')
  if present:tree.mkdir(exist_ok=True)
  gen=source.with_name(source.name.removesuffix('.md')+'.a'+att+'.md')
  gen.unlink(missing_ok=True)
  target=rec/'delivered.md'
  var=env|dict(OUTPUT_ROOT=str(rec),SSHX_RUNNER=str(helpers/'capture'),CARRIER_RC=str(rc))
  p=subprocess.run(['bash',host/entry,flight,att,source,tree,stage,'0','16'],cwd=host,env=var,capture_output=True,timeout=20)
  assert not (rec/'sleep-attempted').exists()
  row=dict(code=p.returncode,launched=target.is_file())
  if phase=='rollback' and body is not None and present and att!='1':
   assert p.returncode==3 and not target.exists() and b'RESUME_FAIL recovery-brief' in p.stdout,(name,p.stderr,p.stdout)
  if target.is_file():
   assert p.returncode==0 and p.stdout.splitlines()[-1]==('RUNNER_EXIT='+str(rc)).encode() and target.read_bytes()==gen.read_bytes()
   assert (rec/'args').read_text().splitlines()==['--flight-id',flight,'--attempt',att,'--stage',stage,'--work-target',str(tree)]
   data=target.read_bytes();row.update(length=len(data),sha256=digest(data),carrier=rc)
   if att=='1':assert data==body
   else:
    assert data.startswith(b'> RESUME NOTE (orchestrator, 2026-09-06T12:13:14Z)') and data.endswith(b'Everything below is the original brief.\n\n'+body)
    row['stable_sha256']=digest(data.replace(str(tree).encode(),b'$WORKTREE'))
  else:
   assert p.returncode==3,(name,p.stdout,p.stderr)
   row['reason']=p.stdout.decode().strip().split()[1]
  rows[name]=row
 return rows
def main():
 out=a/'local';out.mkdir(exist_ok=True)
 original=blob(entry).decode()
 fixture=a/'inputs';fixture.mkdir(exist_ok=True)
 for n in ('architecture','quality','tests'):
  put(fixture/(n+'.md'),(r/f'documented-postb-readiness/local-issued/guide/review-op-fuluo-{n}-r1.md').read_bytes())
 with tempfile.TemporaryDirectory(dir=a) as temp:
  root=Path(temp);host=root/'host';helpers=root/'helpers';work=root/'research';work.mkdir()
  prepare(host,helpers)
  command=(a/'producer/tools/StrataLint.Scribe/bin/Release/net10.0/StrataLint.Scribe.dll').resolve()
  phases=['original'] if len(sys.argv)==1 else ['original','source']
  for phase in phases:
   dest=root/phase;dest.mkdir()
   put(host/entry,original if phase=='original' else select(original,withdraw=True))
   env=os.environ|dict(PATH=str(helpers)+os.pathsep+os.environ['PATH'],LC_ALL='C')
   if phase!='original':
    put(host/'Meta/seat-recovery-brief/mise.toml','# source replay\n')
    script='''#!/bin/sh
test "$1" = -C && test "$3" = exec && test "$4" = http:trureturing-scribe-seat-recovery && test "$5" = -- && test "$6" = trureturing-scribe || exit 98
shift 6
exec dotnet "$SOURCE_ASSEMBLY" "$@"
'''
    put(helpers/'mise',script,True);env['SOURCE_ASSEMBLY']=str(command)
   rows=case_run(host,helpers,work,fixture,phase,env,dest)
   if phase=='original':ref=rows
   else:assert rows==ref
   (a/(phase+'-observation.json')).write_text(json.dumps(dict(host=(a/'fixed.sha').read_text().strip(),source=pin['source_sha'],rows=rows),indent=2)+'\n')
   print(phase,[(k,y['code'],y.get('reason')) for k,y in rows.items()])
if __name__=='__main__':main()
