import argparse, hashlib, json, os, subprocess, sys, tempfile, threading
from pathlib import Path
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlsplit
from unittest.mock import patch

p=argparse.ArgumentParser()
p.add_argument('source',type=Path)
p.add_argument('--stager')
p.add_argument('--released-shard',action='store_true')
a=p.parse_args()
sys.path.insert(0,str(a.source/'tools/scripts/worktree'))
from test_lean_module_remote import VersionedShards
import lean_module_remote as transport
invocations=[]
scenario=None
class Bridge(BaseHTTPRequestHandler):
    def log_message(self,*args): pass
    def do_POST(self):
        req=json.loads(self.rfile.read(int(self.headers['Content-Length'])))
        args=req['args'];uploads=scenario.service;name=None
        if '--paginate' in args:
            path=args[-1]; rid=int(path.split('/releases/')[1].split('/')[0]); data=next(r for r in uploads.releases.values() if r['id']==rid)['assets']
            status,body=0,json.dumps([data])
        else:
            assert args[:3]==['api','--method','POST'] and args[-2]=='--input'
            url=args[3];name=parse_qs(urlsplit(url).query)['name'][0]
            local=Path(args[-1]); data=local.read_bytes()
            assert int(args[7].split(': ')[1])==len(data)
            result=uploads.request(url,method='POST',path=local)
            status,body=(1,'') if mode=='lost' else (0,result.read().decode())
        invocations.append((mode,'upload' if name else 'list'))
        resp=json.dumps({'exit':status,'data':body}).encode()
        self.send_response(200);self.send_header('Content-Length',str(len(resp)));self.end_headers();self.wfile.write(resp)
with tempfile.TemporaryDirectory() as folder:
    path=Path(folder)/'gh'
    path.write_text("""#!/usr/bin/env python3
import json, os, sys, urllib.request
body=json.dumps(dict(args=sys.argv[1:])).encode()
request=urllib.request.Request(os.environ['LOCAL_RELEASE_FIXTURE'],data=body)
reply=json.loads(urllib.request.urlopen(request,timeout=10).read())
sys.stdout.write(reply['data'])
sys.exit(reply['exit'])
""");path.chmod(0o755)
    bridge=ThreadingHTTPServer(('127.0.0.1',0),Bridge)
    thread=threading.Thread(target=bridge.serve_forever,daemon=True);thread.start()
    env={'PATH':str(path.parent)+os.pathsep+os.environ['PATH'],'LOCAL_RELEASE_FIXTURE':f'http://127.0.0.1:{bridge.server_port}/', 'GH_TOKEN':'fixture-token'}
    if a.stager:env['TRURETURING_COMPILER_SHARD_STAGER']=a.stager
    else:os.environ.pop('TRURETURING_COMPILER_SHARD_STAGER',None)
    try:
        with patch.dict(os.environ,env):
            for mode in ('normal','lost','full'):
                scenario=VersionedShards();scenario.setUp()
                try:
                    plan=scenario.plan('a'*40)
                    if a.released_shard:
                        base=Path(os.environ['SHARD_FIXTURE_INPUTS'])
                        historical=json.loads((base/'index.json').read_bytes())
                        group,row=min(historical['shards'].items(),key=lambda pair:pair[1]['bytes'])
                        blob=base/row['asset']
                        assert len(blob.read_bytes())==row['bytes'] and hashlib.sha256(blob.read_bytes()).hexdigest()==row['sha256']
                        plan=dict(schema=historical['schema'],source=historical['source'],kind='compiler',mathlib=historical['mathlib'],version=historical['version'],targets={n:historical['targets'][n] for n in row['members']},shards={group:row})
                        save=lambda: scenario.remote.save(plan,group,blob,row)
                    else:
                        group='Small'
                        save=lambda: scenario.save(plan,b'compiler shard archive')
                    if mode=='full':
                        with patch.object(transport,'CAPACITY',1):
                            scenario.remote.save_split(plan,group,{group:[group]})
                            saved=save()
                    else:saved=save()
                    with patch.object(transport,'CAPACITY',1 if mode=='full' else transport.CAPACITY):
                        assert saved==save()
                    if mode=='full':assert saved['version']==plan['version']+'-part-2'
                    index={**plan,'shards':{group:saved}}
                    scenario.remote.publish(index)
                    assert scenario.remote.latest()==index
                    cached=scenario.ci[saved['key']]
                    assert hashlib.sha256(cached).hexdigest()==saved['sha256']
                    assert scenario.service.files[saved['version'],saved['asset']]==cached
                    catalog=next(row for row in scenario.service.releases[saved['version']]['assets'] if row['name']==saved['asset'])
                    print(json.dumps(dict(mode=mode,sha256=saved['sha256'],size=saved['bytes'],release=saved['version'],asset_id=catalog['id'],index_hash=hashlib.sha256(transport.json_body(index)).hexdigest(),component_calls=[verb for test,verb in invocations if test==mode])))
                finally:scenario.doCleanups()
    finally:bridge.shutdown();bridge.server_close();thread.join()
if a.stager:assert invocations==[('normal','upload'),('lost','upload'),('lost','list'),('full','upload')],invocations
