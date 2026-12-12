"""Run the real cache caller with both published Tools archives on its original host."""
from pathlib import Path
import http.server
import json
import os
import subprocess
import sys
import tempfile
import threading

sys.path.insert(0,str(Path(__file__).resolve().parent))
from xunit_entry import digest,exercise

def main():
    host=Path.cwd()
    control=Path(__file__).resolve().parent
    job=json.loads((control/'inputs.json').read_bytes())
    assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==job['base']
    out=Path(os.environ['RESULT_DIR']);out.mkdir(parents=True)
    previous,new=job['previous'],job['selected']
    lock='Meta/tools-release.json'
    assert json.loads((host/lock).read_bytes())==previous
    assert subprocess.check_output(['git','rev-parse','HEAD:'+lock],text=True).strip()==job['blob']
    profile=host/job['profile']
    assert not profile.exists()
    package=job['component']
    observed={}
    with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as tmp:
        scratch=Path(tmp)
        original=scratch/'original.tar.gz'; selected=scratch/'selected.tar.gz'
        for pin,file in [(previous,original),(new,selected)]:
            subprocess.run(['gh','release','download',pin['version'],'-R','the-omega-institute/trureturing-tools','-p','trureturing-tools.tar.gz','-O',file],check=True)
            assert digest(file.read_bytes())==pin['sha256']
        def install(pin,source):
            (host/lock).write_text(json.dumps(pin,indent=2)+'\n')
            subprocess.run([sys.executable,'-I','-B',host/'.github/scripts/install-tools.py','--archive',source],cwd=host,check=True)
        install(previous,original)
        old=digest((host/job['caller']).read_bytes())
        assert all((host/path).is_file() for path in job['removed'])
        good=scratch/'normal'; bad=scratch/'damaged'
        observed['previous']=exercise(host,out,'previous',good,True)
        hits=[]
        class Broken(http.server.BaseHTTPRequestHandler):
            def do_GET(self):
                hits.append(self.path);self.send_response(200);self.end_headers()
                self.wfile.write(b'altered cache publication contract\n')
            def log_message(self,*args):pass
        profile.parent.mkdir(parents=True,exist_ok=True)
        with http.server.ThreadingHTTPServer(('127.0.0.1',0),Broken) as server:
            thread=threading.Thread(target=server.serve_forever);thread.start()
            try:
                invalid=job['recipe'].replace(package['asset'],f'http://127.0.0.1:{server.server_port}/trureturing-cache-publish-contracts.tar.gz')
                assert invalid!=job['recipe']
                profile.write_text(invalid)
                observed['pin_only']=exercise(host,out,'pin_only',scratch/'pin-only',True)
                assert hits==[]
                profile.write_text(job['recipe'])
                install(new,selected)
                assert all(not (host/path).exists() for path in job['removed'])
                changed=digest((host/job['caller']).read_bytes())
                assert changed!=old
                observed['paired']=exercise(host,out,'paired',good,True)
                profile.write_text(invalid)
                observed['damaged']=exercise(host,out,'damaged',bad,False)
                assert hits
            finally:
                server.shutdown();thread.join()
        profile.write_text(job['recipe'])
        observed['restored']=exercise(host,out,'restored',bad,True)
        install(previous,original)
        assert digest((host/job['caller']).read_bytes())==old and all((host/path).is_file() for path in job['removed'])
        observed['previous_restored']=exercise(host,out,'previous_restored',good,True)
    record=dict(host=job['base'],previous=previous,blob=job['blob'],tools=new,release=package['sha256'],
                old_caller=old,new_caller=changed,pin_only_requests=0,tests=observed)
    (out/'verified.json').write_text(json.dumps(record,indent=2)+'\n')
if __name__=='__main__':main()
