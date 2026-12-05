"""Replay the actual gate after the aggregate retirement on a selected engineering edit."""
from pathlib import Path
import json,os,shutil,subprocess
w=Path.cwd();out=Path(os.environ['ADMISSION_RESULTS']);out.mkdir(parents=True,exist_ok=True)
refs={k:os.environ['ADMISSION_'+k.upper()] for k in ('base','head','rollback')}
def git(*args):return subprocess.check_output(['git',*args],text=True).strip()
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(w),MISE_CEILING_PATHS=str(w.parent),DOTNET_CLI_USE_MSBUILD_SERVER='0',MSBUILDDISABLENODEREUSE='1',SCRIBE_DOTNET=shutil.which('dotnet'))
for k in ('TRURETURING_ADMISSION','TRURETURING_SCRIBE_PROJECTION'):env.pop(k,None)
rows=[];rule=b'/.chrono-harness/state/\n'
for k in ('base','head','rollback'):
 git('switch','--detach','--quiet',refs[k]);git('rm','--','Meta/tools-release.json')
 f=w/'.gitignore';raw=f.read_bytes();assert raw.count(rule)==1
 f.write_bytes(raw.replace(rule,b''));git('add','--','.gitignore');git('commit','-qm','Qualify the current caller after removing its aggregate and original ignore rule')
 base=git('rev-parse','HEAD');f.write_bytes(raw);git('add','--','.gitignore');git('commit','-qm','Restore the original engineering state ignore rule')
 assert git('diff','--name-only',base,'HEAD')=='.gitignore' and not any((w/n).exists() for n in ('tools','build/tools-releases','Meta/tools-release.json'))
 proc=subprocess.run(['make','gate','BASE='+base,'PURPOSE=push'],env=env,capture_output=True)
 (out/(k+'.stdout')).write_bytes(proc.stdout);(out/(k+'.stderr')).write_bytes(proc.stderr)
 lines=proc.stdout.splitlines()
 pick=lambda prefix:[json.loads(line[len(prefix):]) for line in lines if line.startswith(prefix)]
 plan,=pick(b'CI_LOCAL ');checks=pick(b'CI_CHECK ');commands=pick(b'CI_COMMAND ');outputs=[json.loads(x) for x in lines if x.startswith(b'{"executed":')]
 assert plan['hits']['current'] and any(x['check']=='lean-plan' and x['raw_exit']==0 for x in checks),(k,plan,checks)
 assert any(x['check']=='pr-lean' for x in commands) and b'CI_PR_LEAN report_targets=0 program_targets=0' in proc.stdout, (k,proc.stderr[-1000:])
 if k=='head':
  assert len(outputs)==1 and len(outputs[0]['executed'])>=15 and outputs[0]['diagnostics'],(k,checks,proc.stderr[-1200:])
 else:
  assert not outputs and (b'StrataLint.dll' in proc.stderr or b'StrataLint.dll' in proc.stdout),(k,checks,proc.stderr[-1200:])
 assert not (w/'Meta/tools-release.json').exists() and not git('ls-files','--','tools')
 assert not (w/'tools/.release-sha256').exists() and not list((w/'build/tools-releases').glob('*.tar.gz'))
 rows.append(dict(case=k,exit=proc.returncode,plan=plan,checks=checks,rules=[v['executed'] for v in outputs],diagnostics=[v['diagnostics'] for v in outputs]))
 (out/'partial.json').write_text(json.dumps(rows,indent=2)+'\n')
 print(k,proc.returncode,[(v['check'],v['status']) for v in checks],len(outputs),flush=True)
(out/'results.json').write_text(json.dumps(dict(refs=refs,rows=rows),indent=2)+'\n')
