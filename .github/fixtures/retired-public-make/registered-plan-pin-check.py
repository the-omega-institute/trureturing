from pathlib import Path
from hashlib import sha256
import os,sys,json,subprocess,tempfile
binary=Path(sys.argv[1]);mode=sys.argv[2];dest=Path(sys.argv[3]);runs=[]
with tempfile.TemporaryDirectory() as tmp:
    root=Path(tmp); (root/"Meta").mkdir(); (root/".github/actions/lean-compile-layer").mkdir(parents=True)
    prepare=root/".github/actions/lean-compile-layer/prepare-dependencies.sh"
    prepare.write_text('echo prepare >> calls\nexit "$PREP_EXIT"\n')
    workspace=root/"workspace";admission=root/"admission"
    for path,cmd in ((workspace,"program"),(admission,"admission")):
        path.write_text("#!/bin/sh\necho "+cmd+" >> calls\n");path.chmod(0o755)
    for scope,hosted,historical,program,prep_exit in [
       ("Meta/tools-release.json",True,False,True,0),("Meta/tools-release.json",True,False,True,3),
       ("Meta/tools-release.json",True,False,True,143),("Meta/tools-release.json",False,False,True,0),
       ("README.md",True,False,True,0),("Meta/tools-release.json",True,False,False,0),
       ("Meta/tools-release.json",True,True,True,0)]:
        lock=root/"Meta/tools-release.json"
        if historical: lock.write_text("{}")
        else: lock.unlink(missing_ok=True)
        (root/"calls").write_text("");(root/"changed").write_bytes(scope.encode()+b"\0")
        (root/"plan").write_text(json.dumps(dict(programs=["Reg.Support.LegacyRelations.System"] if program else [], targets=[])))
        env=os.environ|dict(GITHUB_ACTIONS="true" if hosted else "false",RUNNER_TEMP=tmp,TRURETURING_PROGRAM_WORKSPACE=str(workspace),TRURETURING_ADMISSION=str(admission),STRATALINT_LEAN_PRODUCER_DLL="issued",PREP_EXIT=str(prep_exit))
        proc=subprocess.run([binary,"read-lean-plan","changed","--read-plan","plan"],cwd=root,env=env,capture_output=True)
        selected=scope=="Meta/tools-release.json" and hosted and program and not historical
        expected=(["prepare"] if selected else [])+([] if selected and prep_exit==143 else (["program"] if program else [])+["admission"])
        assert proc.returncode==(143 if selected and prep_exit==143 else 0),(proc.returncode,proc.stderr)
        actual=(root/"calls").read_text().splitlines();assert actual==expected,(actual,expected,proc.stdout,proc.stderr)
        runs.append(dict(scope=scope,hosted=hosted,historical=historical,program=program,cache_exit=prep_exit,command_exit=proc.returncode,calls=actual))
    prepare.write_bytes((Path.cwd()/'.github/actions/lean-compile-layer/prepare-dependencies.sh').read_bytes())
    (root/'Makefile').write_text('lean-cache-ensure:\n\t@kill -TERM $$$$\n')
    env.update(GITHUB_ACTIONS='true',PREP_EXIT='2')
    lock.unlink(missing_ok=True)
    (root/'calls').write_text('')
    (root/'changed').write_bytes(b'Meta/tools-release.json\0')
    (root/'plan').write_text(json.dumps(dict(programs=['Reg.Support.LegacyRelations.System'],targets=[])))
    result=subprocess.run([binary,'read-lean-plan','changed','--read-plan','plan'],cwd=root,env=env,capture_output=True)
    calls=(root/'calls').read_text().splitlines()
    assert result.returncode==(2 if mode=='new' else 0) and calls==([] if mode=='new' else ['program','admission']),(result.returncode,calls,result.stderr)
    runs.append(dict(real_action=True,signalled_recipe=True,exit=result.returncode,calls=calls))
dest.write_text(json.dumps(dict(binary_sha256=sha256(binary.read_bytes()).hexdigest(),mode=mode,cases=runs),indent=2)+"\n")
