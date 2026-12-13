from pathlib import Path
from hashlib import sha256
import os,subprocess,tempfile,sys,json,tarfile
here=Path(__file__).resolve().parent
exe=Path(sys.argv[1]).resolve()
is_host=exe.is_dir()
if is_host:
    import re
    doc=(exe/'AGENTS.md').read_text()
    blocks=re.findall(r"```sh\n([^\x60]+)\n```",doc)
    retrieve,=[v for v in blocks if v.startswith('test -f "$worktree/Meta/operator-transfer/mise.toml"')]
    push,=[v for v in blocks if v.startswith('"$transfer" push ')]
    pull,=[v for v in blocks if v.startswith('"$transfer" pull ')]
    ins=retrieve+' && printf "%s" "$transfer"'
    binary=Path(subprocess.check_output(['/bin/bash','-c',ins],env=os.environ|{'worktree':str(exe)},text=True))
    assert binary.is_absolute() and binary.is_file()
else:binary=exe
receipt=Path(sys.argv[2])
kind=sys.argv[3]
if kind=='check':
    archives=[(here/'fixed.tar.gz','0efb43362e29e2fc2fbf19cb23d8af7486f3a4a25ccddfa30a84385fe2f0abbb'),(here.parent/'gates-local-36448/consumers-63/tools.tar.gz','a5295811caa3cb9d8083a94f428bb03d26d10f0b816916fe9dc5cc6d5482e117')]
else:archives=[(Path(sys.argv[3]),sys.argv[4])]
def digest(b):return sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as tmp:
    root=Path(tmp)
    proxy=root/'nyxid'
    proxy.write_text("""#!/bin/sh
set -eu
[ "$1 $2 $3 $4 $5" = "ssh exec --principal tester fixture" ]
[ "$#" = 6 ] && [ -z "${NYXID_ACCESS_TOKEN+x}" ] || exit 9
[ "$FAIL" != offline ] || exit 29
exec /bin/sh -c "$6"
""")
    proxy.chmod(0o755)
    timer=root/'timeout'
    timer.write_text('#!/bin/sh\n[ "$1" = 60 ] || exit 1\nshift\nexec "$@"\n')
    timer.chmod(0o755)
    hashes=[]
    output={}
    for archive,expected in archives:
        assert digest(archive.read_bytes())==expected
        originals={}
        with tarfile.open(archive) as tar:
            for mode in ('pull','push'):
                data=tar.extractfile('tools/scripts/agent/openproblem/op-file-'+mode+'.sh').read()
                originals[mode]=digest(data)
                (root/(mode+'.sh')).write_bytes(data)
        hashes.append(originals)
        def cases(legacy):
            with tempfile.TemporaryDirectory(dir=root) as t:
                job=Path(t)
                env=dict(PATH=tmp+':/usr/bin:/bin',LC_ALL='C',OP_SSH_PRINCIPAL='tester',OP_SSH_SERVICE='fixture',OP_TRANSFER_CHUNK='13',HOME=t,NYXID_ACCESS_TOKEN='must-not-leak')
                def invoke(op,*args,fail='no',base=env):
                    env=base.copy()
                    cmd=['/bin/bash',root/(op+'.sh')] if legacy else [exe,op]
                    if is_host and not legacy:
                        launch=retrieve+' && '+(push if op=='push' else pull)
                        if args:
                            call=[op,*args]
                            launch_env=dict(brief=args[0],remote_brief=args[1],remote_bundle=args[0],bundle=args[1])
                        else:launch_env={}
                        env.update(worktree=str(exe),**launch_env)
                        env.update({k:v for k,v in os.environ.items() if k.startswith('MISE_') or k=='HOME'})
                        env['PATH']=tmp+':'+os.environ['PATH']
                        cmd=['/bin/bash','-c',launch]
                        args=()
                    result=subprocess.run([*cmd,*args],cwd=t,env=env|{'FAIL':fail},capture_output=True,text=True,timeout=30)
                    return (result.returncode,result.stdout.strip())
                results=[]
                for original in (b'hi\n',bytes(range(256))):
                    (job/'src').write_bytes(original)
                    for op,source,dest in [('push','src','remote/copy'),('pull','remote/copy','out')]:
                        result=invoke(op,source,dest)
                        assert result==(0,op.upper()+'_OK '+dest+' '+digest(original)),result
                        assert (job/dest).read_bytes()==original
                        results.append(result)
                for op,args,fail,status in [('push',[],'no',1),('pull',[],'no',1),('push',['missing','old'],'no',5),('pull',['missing','old'],'no',2),('push',['src','old'],'offline',2),('pull',['src','old'],'offline',2)]:
                    item=invoke(op,*args,fail=fail)
                    assert item[0]==status,item
                    results.append(item)
                return results
        original=cases(True)
        native=cases(False)
        assert original==native,(original,native)
        output[expected]=native
    assert all(row==hashes[0] for row in hashes)
    result=dict(scripts=hashes[0],binary=digest(binary.read_bytes()),cases=output)
    receipt.write_text(json.dumps(result,indent=2)+'\n')
    print(result['scripts'],sum(len(s) for s in output.values()))
