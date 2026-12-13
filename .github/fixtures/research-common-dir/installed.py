from pathlib import Path
import hashlib,json,os,platform,subprocess,sys,tempfile
p=Path(__file__).resolve().parent
host=Path.cwd();assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==os.environ['SUBJECT_SHA']
b=json.loads((p/'binding.json').read_text());selected=json.loads((host/'Meta/tools-release.json').read_text())
assert all(selected[k]==b['candidate'][k] for k in selected)
pins=[]
with tempfile.TemporaryDirectory() as tmp:
 for k in ('original','candidate'):
  root=Path(tmp)/k;root.mkdir();pin=b[k]
  subprocess.run(['gh','release','download',pin['version'],'-R','the-omega-institute/trureturing-tools','-p','trureturing-tools.tar.gz','-D',root],check=True)
  payload=root/'trureturing-tools.tar.gz';assert hashlib.sha256(payload.read_bytes()).hexdigest()==pin['sha256'];pins.append(payload)
 out=Path(os.environ['RUNNER_TEMP'])/'verified.json'
 subprocess.run([sys.executable,'-IB',p/'measure.py',*pins,host/'Meta/research-worktree/mise.toml',p/'previous.toml',out],check=True)
 got=json.loads(out.read_bytes());plat='chrono-worktree-'+{'Darwin':'macos-aarch64','Linux':'linux-aarch64'}[platform.system()]
 assert got['binary']==b['new_binary'][plat] and got['rollback_binary']==b['old_binary'][plat]
 for k,x in b['files'].items():assert got['original_sources'][k]==x['original'] and got['installed_sources'][k]==x['selected']
