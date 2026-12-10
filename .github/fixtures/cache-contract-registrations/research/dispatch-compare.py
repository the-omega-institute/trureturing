"""Compare two commands around one real Codex seat without submitting agent work."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json,os,re,subprocess,sys
chosen,reference,codex=map(lambda p:Path(p).resolve(),sys.argv[1:])
with TemporaryDirectory(prefix='dispatch-') as tmp:
    root=Path(tmp).resolve()
    lane=root/'qualify-lane';peer=root/'qualify-lane-2';alias=root/'alias'
    for path in (lane,peer):
        subprocess.run(['git','init','--quiet','-b','observed-dispatch',path],check=True)
    alias.symlink_to(lane,target_is_directory=True)
    rows={}
    def compare(key,args,code):
        outputs=[]
        for entry in (chosen,reference):
            r=subprocess.run([entry,*args],cwd=root,capture_output=True)
            assert r.returncode==code,(key,entry,r.returncode,r.stdout,r.stderr)
            outputs.append((r.stdout,r.stderr))
        assert outputs[0]==outputs[1],(key,outputs)
        stdout,stderr=(v.decode().replace(str(root),'$SCRATCH') for v in outputs[0])
        rows[key]=dict(exit=code,stdout=stdout,stderr=stderr)
    compare('usage',[],64);compare('missing',['missing'],65);compare('free',[lane],0)
    process=subprocess.Popen([codex,'exec','-C',lane,'-'],stdin=subprocess.PIPE,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
    try:
        compare('busy',[lane],1);compare('relative',[lane],1)
        compare('alias',[alias],1);compare('sibling',[peer],0)
        assert re.fullmatch(r'LANE_BUSY lane=\$SCRATCH/qualify-lane procs=[1-9][0-9]* branch=observed-dispatch\n',rows['busy']['stdout'])
    finally:
        process.terminate();process.wait(timeout=10);process.stdin.close()
    compare('release',[lane],0)
    assert rows['release']==rows['free']
    print(json.dumps(rows,sort_keys=True))
