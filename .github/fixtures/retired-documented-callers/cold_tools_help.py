from pathlib import Path
import hashlib,json,os,platform,subprocess,tempfile,shutil
PROFILE='Meta/tools-help/mise.toml'
TOOL='http:trureturing-tools-help'
BINARY='trureturing-tools-help'
DIGEST='b5621f49a85c3cae00b5d839f2634806e31c72d5a1046aad0b7a6d2f0a95bfa2'
INPUTS=[PROFILE,'Makefile','CLAUDE.md','docs/CONTRIBUTING.md']
PHASES=['selected','cold','bad-checksum','missing','restored']
def digest(b):return hashlib.sha256(b).hexdigest()
def verify_phase_evidence(payload,output):
    out=Path(output);assert payload['system'] in ('Linux','Darwin') and payload['arch'] in ('aarch64','arm64')
    assert not payload['source_lock_during_cold']
    assert payload['asset']==DIGEST and set(payload['records'])==set(PHASES)
    for state,row in payload['records'].items():
        raw=(out/(state+'.stdout')).read_bytes();err=(out/(state+'.stderr')).read_bytes()
        assert row['argv']==['make','--no-print-directory','tools-help'] and row['stdout']==digest(raw) and row['stderr']==digest(err)
        if state in ('missing','bad-checksum'):
            assert row['exit']!=0 and not raw
            if state=='bad-checksum':assert b'checksum' in err.lower(),err
        else:assert row['exit']==0 and digest(raw)==DIGEST and len(raw.splitlines())==31 and not err,(state,err)
def qualify_host(root,output,retired=False):
    root=Path(root).resolve();out=Path(output).resolve();out.mkdir(exist_ok=True,parents=True)
    original=(root/PROFILE).read_bytes()
    system,arch=platform.system(),platform.machine()
    env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(root),MISE_YES='1',MISE_CEILING_PATHS=str(root.parent),MAKEFLAGS='--no-print-directory')
    base=['mise','--quiet','-C',root/Path(PROFILE).parent]
    def call(args,workenv=env):
        return subprocess.check_output(args,cwd=root,env=workenv,text=True).strip()
    def run_case(name,workenv=env):
        argv=['make','--no-print-directory','tools-help'];p=subprocess.run(argv,cwd=root,env=workenv,capture_output=True,timeout=240)
        for stream,raw in [('stdout',p.stdout),('stderr',p.stderr)]: (out/(name+'.'+stream)).write_bytes(raw)
        rows[name]=dict(argv=argv,exit=p.returncode,stdout=digest(p.stdout),stderr=digest(p.stderr))
    rev=call(['git','rev-parse','HEAD']);rows={}
    assert (root/'CLAUDE.md').read_text().count('`make tools-help`')==2
    guide=(root/'docs/CONTRIBUTING.md').read_text();assert 'Use `make help` for host commands and `make tools-help`' in guide and guide.count('make -C tools help')==1 and 'cd ../trureturing-historical\nmake -C tools help' in guide
    call(base+['install',TOOL])
    installed=Path(call(base+['where',TOOL]));binary=installed/BINARY
    assert digest(binary.read_bytes())==DIGEST
    run_case('selected')
    with tempfile.TemporaryDirectory(dir=root.parent) as temp:
        stash=Path(temp); moved=[]
        try:
            for i,k in enumerate(['tools','Meta/tools-release.json','build/tools-releases']):
                f=root/k
                if f.exists() or f.is_symlink():
                    assert not retired,k
                    dest=stash/('old-'+str(i));f.rename(dest);moved.append((f,dest))
            absent=all(not os.path.lexists(root/k) for k in ['tools','Meta/tools-release.json','build/tools-releases'])
            assert absent
            run_case('cold',env|{'MISE_OFFLINE':'1'})
            try:
                assert DIGEST.encode() in original
                (root/PROFILE).write_bytes(original.replace(DIGEST.encode(),b'f'*64))
                fresh=env|{'MISE_DATA_DIR':str(stash/'bad-data'),'MISE_CACHE_DIR':str(stash/'bad-cache'),'MISE_STATE_DIR':str(stash/'bad-state')}
                run_case('bad-checksum',fresh)
            finally:(root/PROFILE).write_bytes(original)
            invisible=env|{'MISE_OFFLINE':'1','MISE_AUTO_INSTALL':'0','MISE_DATA_DIR':str(stash/'empty'),'MISE_CACHE_DIR':str(stash/'empty-cache'),'MISE_STATE_DIR':str(stash/'empty-state'),'PATH':os.pathsep.join(str(x) for x in os.get_exec_path(env) if 'trureturing-tools-help' not in x)}
            run_case('missing',invisible)
            run_case('restored',env|{'MISE_OFFLINE':'1'})
        finally:
            for f,d in reversed(moved):d.rename(f)
    payload={'system':system,'arch':arch,'revision':rev,'inputs':{k:digest((root/k).read_bytes()) for k in INPUTS},'asset':DIGEST,'source_lock_during_cold':not absent,'records':rows}
    verify_phase_evidence(payload,out)
    return payload

def qualify_checkout(root, output, reference):
    root = Path(root).resolve()
    dest = Path(output).resolve()
    revision = subprocess.check_output(["git","-C",root,"rev-parse","HEAD"],text=True).strip()
    assert revision == reference["retired"]
    assert not subprocess.check_output(["git","-C",root,"ls-tree","HEAD","--","tools","Meta/tools-release.json"])
    payload = qualify_host(root,dest,retired=True)
    payload["reference"] = {key:reference[key] for key in ("base","retired","release")}
    verify_evidence(payload,dest,reference)
    (dest/"tools-help-verified.json").write_text(json.dumps(payload,indent=2)+"\n")
    return payload

def verify_evidence(payload,dest,reference):
    verify_phase_evidence(payload,dest)
    assert payload["revision"] == reference["retired"] and payload["inputs"] == reference["inputs"]
    assert payload["reference"] == {key:reference[key] for key in ("base","retired","release")}
    runner={("Linux","aarch64"):"ubuntu-24.04-arm",("Darwin","arm64"):"macos-26"}[payload["system"],payload["arch"]]
    host = reference["platforms"][runner]
    assert set(host["original_outputs"]) == {"226-help","226-default","229-help","229-default","producer-default","trureturing-tools-help"}
    assert set(host["original_outputs"].values()) == {payload["asset"]} == {reference["release"]["files"][BINARY]}
    for phase in ("selected","cold","restored"):
        assert payload["records"][phase]["stdout"]==host["qualified_stdout"]==payload["asset"]
