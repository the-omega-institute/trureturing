from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys,tarfile,tempfile,threading,contextlib,http.server
p=Path(__file__).resolve().parent;r=p.parents[2]
def sha(data):return hashlib.sha256(data).hexdigest()
def call(args,**opts):return subprocess.run(list(map(str,args)),capture_output=True,**opts)
def must(args,**opts):
    v=call(args,**opts);assert v.returncode==0,(args,v.stderr);return v.stdout
def load(archive):
    with tarfile.open(archive) as g:return {n:g.extractfile('tools/scripts/agent/openproblem/'+n).read() for n in ['op-require-base.sh','op-seat-run.sh','op-land.sh']}
def check(binary,archive,stage,output,previous):
    scripts=load(archive);prefix=b'P="${1:?worktree path}"\n'
    assert scripts['op-require-base.sh'].count(prefix)==1
    candidate=scripts['op-require-base.sh'].replace(prefix,prefix+b'\n'+stage)
    with tempfile.TemporaryDirectory(prefix='research membership ') as tmp:
        scratch=Path(tmp).resolve();anchor=scratch/'primary';linked=scratch/'linked worktree';foreign=scratch/'second clone';outside=scratch/'outside';outside.mkdir()
        must(['git','init','--quiet',anchor]);must(['git','-C',anchor,'config','user.name','Fixture']);must(['git','-C',anchor,'config','user.email','fixture@invalid'])
        scripts_dir=anchor/'tools/scripts/agent/openproblem';scripts_dir.mkdir(parents=True)
        for n,b in scripts.items():
            f=scripts_dir/n;f.write_bytes(b);f.chmod(0o755)
        must(['git','-C',anchor,'add','-A']);must(['git','-C',anchor,'commit','-qm','Historic research callers']);must(['git','-C',anchor,'worktree','add','--quiet','--detach',linked]);must(['git','clone','-q','--no-hardlinks',anchor,foreign])
        alias=scratch/'symbolic alias';alias.symlink_to(anchor)
        seat=scratch/'seats'/'case';seat.mkdir(parents=True);(seat/'cwd.txt').write_text(str(foreign)+'\n');(seat/'schema.json').write_text('{"type":"object","properties":{},"additionalProperties":false,"required":[]}\n');(seat/'prompt.txt').write_text('Only exercise the pre-dispatch refusal.\n')
        explicit=str(anchor/'.git');missing=str(scratch/'absent')
        data = [('canonical','op-require-base.sh',[anchor],0),('linked','op-require-base.sh',[linked],0),('alias','op-require-base.sh',[alias],0),('different','op-require-base.sh',[foreign],7),('missing','op-require-base.sh',[missing],9),('nonrepository','op-require-base.sh',[outside],9),('explicit','op-require-base.sh',[linked,explicit],0),('bad-expected','op-require-base.sh',[linked,missing],9),('foreign-explicit','op-require-base.sh',[foreign,explicit],7),('seat','op-seat-run.sh',['case'],7),('land','op-land.sh',[foreign,'D5/S3/Example','fixture-lane','Fixture'],7)]
        env=dict(os.environ,OP_SEAT_ROOT=str(seat.parent),MISE_TRUSTED_CONFIG_PATHS=str(scratch));env.pop('OP_BASE_GIT',None)
        def measure():
            result={}
            for name,leaf,args,code in data:
                v=call(['bash',scripts_dir/leaf,*args],cwd=outside,env=env);assert v.returncode==code,(name,v.returncode,v.stdout,v.stderr)
                result[name]=[code,v.stdout.decode().replace(str(scratch),'<fixture>'),v.stderr.decode().replace(str(scratch),'<fixture>')]
            assert not (seat/'run.log').exists() and not (foreign/'.lake').exists()
            return result
        original=measure()
        # An unchecked clone cannot select the executable used for membership.
        rejected_profile=foreign/'Meta/research-worktree';rejected_profile.mkdir(parents=True)
        (rejected_profile/'mise.toml').write_text('invalid target configuration\n')
        profile=anchor/'Meta/research-worktree';profile.mkdir(parents=True)
        with contextlib.ExitStack() as stack:
            binary_data=Path(binary).read_bytes()
            class File(http.server.BaseHTTPRequestHandler):
                def do_GET(self):
                    self.send_response(200);self.send_header('Content-Length',str(len(binary_data)));self.end_headers();self.wfile.write(binary_data)
                def log_message(self,*args):pass
            srv=stack.enter_context(http.server.ThreadingHTTPServer(('127.0.0.1',0),File));worker=threading.Thread(target=srv.serve_forever,daemon=True);worker.start()
            stack.callback(worker.join);stack.callback(srv.shutdown)
            def activate(asset):
                nonlocal binary_data
                binary_data=Path(asset).read_bytes()
                pin=f'[tools."http:chrono-worktree"]\nversion = "0.1.28-test.{sha(binary_data)[:12]}"\nurl = "http://127.0.0.1:{srv.server_port}/chrono-worktree"\nchecksum = "sha256:{sha(binary_data)}"\n'
                (profile/'mise.toml').write_text(pin)
            activate(binary)
            env['MISE_DATA_DIR']=str(scratch/'mise-data');env['MISE_CACHE_DIR']=str(scratch/'mise-cache');env['MISE_STATE_DIR']=str(scratch/'mise-state')
            must(['mise','trust',str(profile/'mise.toml')],cwd=profile,env=env)
            (scripts_dir/'op-require-base.sh').write_bytes(candidate)
            # Preserve the calling environment's manager before the historic scripts set PATH.
            prefix = b'export PATH='
            selector = b'OP_BASE_MISE=$(command -v mise) || OP_BASE_MISE=\ncase "$OP_BASE_MISE" in /*) export OP_BASE_MISE ;; *) unset OP_BASE_MISE ;; esac\n'
            for leaf in ('op-land.sh','op-seat-run.sh'):
                assert scripts[leaf].count(prefix)==1
                (scripts_dir/leaf).write_bytes(scripts[leaf].replace(prefix,selector+prefix,1))
            observed=measure()
            assert observed==original,[(n,original[n],observed[n]) for n in original if original[n]!=observed[n]]
            activate(previous)
            rollback=call(['bash',scripts_dir/'op-require-base.sh',linked],cwd=outside,env=env)
            assert rollback.returncode==9 and b'BASE_CHECK_PROVIDER_FAILED' in rollback.stderr,(rollback.stdout,rollback.stderr)
            rollback_digest=sha(binary_data)
            activate(binary)
            assert measure()==original
            report=dict(provider_rollback={'sha256':rollback_digest,'exit':rollback.returncode,'stderr':rollback.stderr.decode()},restored=True,binary=sha(binary_data),original_guard=sha(scripts['op-require-base.sh']),candidate_guard=sha(candidate),cases=observed)
            Path(output).write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':check(*sys.argv[1:3],Path(sys.argv[3]).read_bytes(),sys.argv[4],sys.argv[5])
