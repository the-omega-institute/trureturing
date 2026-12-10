from pathlib import Path
import hashlib,os,sys,subprocess,json,platform,tempfile,tarfile
p=Path(__file__).resolve().parent;host=Path.cwd()
read=lambda f:json.loads(f.read_bytes())
def call(*args):return subprocess.check_output(list(map(str,args)))
assert call('git','rev-parse','HEAD').decode().strip()==os.environ['SUBJECT_SHA']
b=read(p/'identity.json');old=read(host/'Meta/tools-release.json')
with tempfile.TemporaryDirectory() as tmp:
 work=Path(tmp);call('gh','release','download',old['version'],'-R','the-omega-institute/trureturing-tools','-p','trureturing-tools.tar.gz','-D',work)
 original=work/'trureturing-tools.tar.gz';assert hashlib.sha256(original.read_bytes()).hexdigest()==old['sha256']
 src=work/'caller';src.mkdir();call('git','-C',src,'init','-q');call('git','-C',src,'fetch','--quiet','--depth=1','--filter=blob:none','--no-tags','https://github.com/the-omega-institute/trureturing-tools.git',b['source'])
 assert call('git','-C',src,'rev-parse','FETCH_HEAD').decode().strip()==b['source']
 candidate=work/'candidate.tgz'
 with tarfile.open(candidate,'w:gz') as archive:
  for name in ('op-land.sh','op-seat-run.sh','op-require-base.sh'):
   target='tools/scripts/agent/openproblem/'+name;f=work/name;f.write_bytes(call('git','-C',src,'show',b['source']+':'+target));archive.add(f,arcname=target)
 out=Path(os.environ['RUNNER_TEMP'])/'verified.json'
 call(sys.executable,'-IB',p/'measure.py',original,candidate,p/'current.toml',p/'previous.toml',out)
 result=read(out);asset='chrono-worktree-'+{'Linux':'linux-aarch64','Darwin':'macos-aarch64'}[platform.system()]
 assert result['binary']==b['new_binary'][asset] and result['rollback_binary']==b['old_binary'][asset]
