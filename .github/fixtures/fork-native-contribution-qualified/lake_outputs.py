"""Bind generated Reg overrides and paired Lake config files to the actual toolchain."""
import hashlib,json,os,platform,re,runpy,stat,subprocess,tempfile
from pathlib import Path
topology=runpy.run_path(str(Path(__file__).with_name('topology_provenance.py')))
def qualify(host,owners,artifacts):
 names=set(owners['unattributed_files'])
 if not names:return {}
 if owners['unattributed_links']:raise ValueError('unattributed links in the contribution worktree')
 cache=artifacts.parent/'verified-fork-archives';cache.mkdir(exist_ok=True)
 runtime=topology['get_archive'](topology['pinned'](host/topology['RUNTIME_PROFILES'][0],topology['RUNTIME']),cache)
 with tempfile.TemporaryDirectory(dir=cache) as scratch:
  expected=topology['regenerate_overrides'](host,Path(scratch),runtime,os.environ.copy(),host)
 lean=subprocess.check_output(['lean','--version'],cwd=host,text=True)
 revision,=re.findall(r'\b[0-9a-f]{40}\b',lean)
 arch={'Linux':'aarch64-unknown-linux','Darwin':'arm64-apple-darwin'}[platform.system()]
 evidence={}
 for name in sorted(names):
  path=host/name
  if not stat.S_ISREG(path.lstat().st_mode):raise ValueError(name)
  digest=owners['files'][name]
  if name in expected:
   if digest!=expected[name] or path.stat().st_mode & 0o111:raise ValueError('regenerated override differs: '+name)
   evidence[name]=dict(generator='trureturing-reg-workspace prepare',sha256=digest)
   continue
  match=topology['LAKE_TRACE'].fullmatch(name)
  if not match:raise ValueError('unexplained material: '+name)
  if match[2]:
   trace=json.loads(path.read_bytes())
   if not (name.removesuffix('.trace') in names and trace['idx']==int(match[1]) and trace['leanHash']==revision and trace['platform'].startswith(arch) and re.fullmatch('[0-9a-f]{16}',trace['configHash'])):raise ValueError('Lake trace differs: '+name)
   evidence[name]=dict(generator='Lake',sha256=digest,trace=trace)
  else:
   with path.open('rb') as stream:magic=stream.read(5)
   if name+'.trace' not in names or magic!=b'olean':raise ValueError('Lake object differs: '+name)
   evidence[name]=dict(generator='Lake',sha256=digest,trace_file=name+'.trace')
 return evidence
