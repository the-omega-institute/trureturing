import os,json,subprocess,sys,tempfile
from pathlib import Path
from choose import entry,select
a=Path(__file__).resolve().parent;r=a.parent
sys.path.append(str(r/'documented-seat-runner'))
from observe import install,sourced,released,test_tools,digest
from select_runner import path as resolver,select as selected_runner
from runner_profile import profile as runtime_profile
def matrix(host,work,tools,phase,extra,brief_source=None,direct=None):
 cases=[
 ('fresh','1',[],[],[],[],0,'0','1'),
 ('live-only','1',[],['1'],[],[],0,'0','2'),
 ('legacy-only','1',['1'],[],[],[],0,'0','1'),
 ('shared','1',['1'],['1'],[],[],0,'0','2'),
 ('first-hole','2',[],['2','3','5'],[],[],0,'0','4'),
 ('orphan-link','1',[],[],['1'],[],0,'0','2'),
 ('regular-file','1',[],[],[],['1'],0,'0','2'),
 ('limit','39',[],['39','40'],[],[],3,None,None),
 ('above-free','48',[],[],[],[],0,'0','48'),
 ('above-taken','48',[],['48'],[],[],3,None,None),
 ('leading-zero','02',[],[],[],[],0,'0','02'),
 ('usage-rejection','x',[],[],[],[],0,'64','x'),
 ]
 result={};brief=work/'research.md';install(brief,(brief_source or r/'documented-postb-readiness/local-issued/guide/review-op-fuluo-architecture-r1.md').read_bytes())
 for name,att,legacy,real,links,files,expected,marker,selection in cases:
  tmp=work/(phase+'-'+name);tmp.mkdir();root=tmp/'runtime';root.mkdir();old=tmp/'tmp';old.mkdir()
  flight='f'*24
  for n in legacy:(old/'consensus-rnd/sshx'/flight/('attempt-'+n)).mkdir(parents=True)
  for n in real:(root/flight/('attempt-'+n)).mkdir(parents=True)
  for n in links:
   (root/flight).mkdir(exist_ok=True);(root/flight/('attempt-'+n)).symlink_to(tmp/'missing')
  for n in files:install(root/flight/('attempt-'+n),b'pre-existing')
  env=os.environ|extra|dict(PATH=str(tools)+os.pathsep+extra.get('PATH',os.environ['PATH']),SSHX_HOME=str(root),TMPDIR=str(old),DISPATCH_GATE_ROUNDS='1',DISPATCH_GATE_SLEEP='0',FAKE_MODE='success',FAKE_VERDICT='approve')
  if direct:
   p=subprocess.run([*direct,flight,att],cwd=host,env=env,capture_output=True,timeout=25)
   if phase!='rollback':
    assert p.returncode==expected and p.stdout.decode().strip()==(selection if expected==0 else 'DISPATCH_FAIL no-free-attempt for '+flight),(name,p.stdout,p.stderr)
   else:assert p.returncode!=0 and not p.stdout,(name,p.stdout,p.stderr)
   result[name]=dict(code=p.returncode,attempt=p.stdout.decode().strip() if p.returncode==0 else None)
   continue
  proc=subprocess.run(['bash',host/entry,flight,att,brief,work,'review','0','16'],cwd=host,env=env,capture_output=True,timeout=25)
  output=proc.stdout.decode().splitlines();args=[line.split('attempt=')[1] for line in output if line.startswith('FLIGHT ')]
  observed=dict(code=proc.returncode,attempt=args[0] if args else None,
    marker=next((line.partition('=')[2] for line in output if line.startswith('RUNNER_EXIT=')),None),
    launched=any((root/flight).glob('*/worker.stdout.log')))
  if phase=='selected':
   assert (observed['code'],observed['attempt'],observed['marker'])==(expected,selection,marker),(name,observed,proc.stdout[-260:],proc.stderr[-390:])
   if expected==3:assert proc.stdout.decode().splitlines()[-1]=='DISPATCH_FAIL no-free-attempt for '+flight
  if phase=='rollback':assert observed['code']==3 and not observed['launched'] and observed['attempt'] is None,(name,observed)
  result[name]=observed
 return result
def main():
 with tempfile.TemporaryDirectory(dir=a) as temp:
  t=Path(temp).resolve();host=t/'host';work=t/'work tree';tools=t/'bin';work.mkdir();test_tools(tools)
  plugin=t/'plugins';plugin.mkdir();(plugin/'v1.0.0-beta.58').symlink_to(released('58'),target_is_directory=True)
  # Both tracks use the same upstream runner and only the requested attempt provider changes.
  binpath=Path(sys.argv[1]).resolve()
  install(host/resolver,sourced(resolver));install(host/entry,sourced(entry))
  original=matrix(host,work,tools,'original',dict(SSHX_PLUGIN_ROOT=str(plugin)))
  for n in ('fresh','live-only','legacy-only','shared'):print(n,original[n],flush=True)
  install(host/entry,select(sourced(entry).decode(),withdraw=True))
  install(host/resolver,selected_runner(sourced(resolver).decode()))
  install(host/'Meta/research-seat-runner/mise.toml',runtime_profile('58'))
  install(host/'Meta/research-seat-attempt/mise.toml','# source comparison only\n')
  import shutil
  real_mise=shutil.which('mise');assert real_mise
  install(tools/'mise','''#!/bin/sh
if [ "$3" = exec ] && [ "$4" = http:trureturing-seat-attempt ]; then
 test "$5" = -- && test "$6" = trureturing-seat-attempt || exit 98
 shift 6; exec "$SELECTOR" "$@"
fi
exec "$REAL_MISE" "$@"
''',True)
  miseenv=dict(MISE_DATA_DIR=str(r/'documented-seat-runner/probe-data'),MISE_CACHE_DIR=str(t/'cache'),MISE_STATE_DIR=str(t/'state'),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(t),MISE_QUIET='1',REAL_MISE=real_mise,SELECTOR=str(binpath),SSHX_PLUGIN_ROOT='')
  candidate=matrix(host,work,tools,'selected',miseenv)
  out=dict(original=original,selected=candidate,source_runner='451eee00c3212a0f419dc4dc33d642735ec1b10c',source_tools='df78500cb7a36e40b40eae6c09ad25d1a66f8306')
  (a/'comparison.json').write_text(json.dumps(out,indent=2)+'\n');print('selected',len(candidate),flush=True)
if __name__=='__main__':main()
