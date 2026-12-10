"""Replay the pinned upstream runner through the installed dispatch, waiter and recovery entry points."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from observe import capture, digest, dispatch, install, resume, test_tools
from runner_profile import component, profile, releases
from select_runner import path as resolver

def call(*args, cwd=None, env=None):
    return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env)

def runner_tree(config, env):
    call("mise","-C",config.parent,"install",component,env=env)
    return Path(call("mise","-C",config.parent,"where",component,env=env).decode().strip())

def direct(runtime, work, phase, env, files):
    flight="c"*24
    folder=work/("run-"+phase)
    folder.mkdir()
    old=folder/("d"*24)
    install(old/"attempt-1/status.json",'{"status":"COMPLETE"}')
    for p in [*old.rglob("*"),old]:
        os.utime(p,(100000000,100000000))
    rows={}
    for attempt,mode,code in [(1,"success",0),(2,"missing_sentinel",1)]:
        proc=subprocess.run(["bash",runtime,"--flight-id",flight,"--attempt",str(attempt),"--stage","review","--work-target",work/"actual worktree"],
                            input=files[attempt-1].read_bytes(),env=env|dict(SSHX_HOME=str(folder),FAKE_MODE=mode,FAKE_VERDICT="approve"),capture_output=True,timeout=20)
        attempt_dir=folder/flight/("attempt-"+str(attempt))
        status=json.loads((attempt_dir/"status.json").read_bytes())
        assert proc.returncode==code and status["reason_code"]==("COMPLETE" if code==0 else "SENTINEL_MISSING")
        assert (attempt_dir/"brief.md").read_bytes().startswith(files[attempt-1].read_bytes())
        rows[mode]=dict(code=code,reason=status["reason_code"],input_sha256=digest(files[attempt-1].read_bytes()))
    return rows,old.exists()

def main():
    host=Path(sys.argv[1]).resolve();assets=Path(sys.argv[2]).resolve();mode=sys.argv[3];out=Path(sys.argv[4]).resolve()
    binding=json.loads((assets/"binding.json").read_bytes())
    assert call("git","rev-parse","HEAD",cwd=host).decode().strip()==binding[mode]
    dest=Path("Meta/research-seat-runner/mise.toml")
    selected=(host/dest).read_bytes()
    assert selected==profile("58").encode() and digest(selected)==binding["profile_sha256"]
    out.mkdir(parents=True,exist_ok=True)
    state={}
    with tempfile.TemporaryDirectory() as temporary:
        work=Path(temporary).resolve()
        repo=work/"host";repo.mkdir()
        (work/"actual worktree").mkdir()
        call("git","init","-q",work/"actual worktree")
        config=repo/dest;install(config,selected)
        call("git","init","-q",repo)
        data=work/"data";tools=work/"test-bin"
        env=os.environ|dict(MISE_DATA_DIR=str(data),MISE_STATE_DIR=str(work/"state"),MISE_CACHE_DIR=str(work/"cache"),
                            MISE_CEILING_PATHS=str(work),MISE_TRUSTED_CONFIG_PATHS=str(repo),MISE_QUIET="1",
                            TMPDIR=str(work),DISPATCH_GATE_ROUNDS="1",DISPATCH_GATE_SLEEP="0",NO_COLOR="1")
        env.pop("SSHX_RUNNER",None);env.pop("SSHX_PLUGIN_ROOT",None)
        tree=runner_tree(config,env)
        test_tools(tools,tree)
        argsenv=env|dict(PATH=str(tools)+os.pathsep+os.environ["PATH"])
        inputs=[]
        for name,sha in binding["inputs"].items():
            file=work/"inputs"/name
            install(file,(assets/name).read_bytes())
            assert digest(file.read_bytes())==sha
            inputs.append(file)
        if mode=="normal":
            assert not (host/dispatch).exists()
            aggregate="Meta/tools-release.json";installer=".github/scripts/install-tools.py"
            install(repo/installer,(host/installer).read_bytes())
            optional=Path("Meta/seat-dispatch-brief/mise.toml")
            # The public renderer assembles the same supplied bytes when present.
            if (host/optional).is_file():install(repo/optional,(host/optional).read_bytes())
            old_profile=work/"plugins"/"1.0.0-beta.58"
            old_profile.parent.mkdir();old_profile.symlink_to(tree,target_is_directory=True)
            phases=[("historical","58"),("selected","58"),("rollback","57"),("restored","58")]
        else:
            assert mode=="joint" and not (host/"Meta/tools-release.json").exists() and not (host/dispatch).exists()
            phases=[("selected","58"),("rollback","57"),("restored","58")]
        for phase,version in phases:
            if mode=="normal" and phase in ("historical","selected"):
                if phase=="historical":
                    config.unlink()
                    install(repo/aggregate,json.dumps(binding["historical_aggregate"]).encode())
                else:
                    install(repo/aggregate,(host/aggregate).read_bytes())
                call(sys.executable,"-I","-B",repo/installer,"--archive-only",cwd=repo)
                expected=binding["original_resolver"] if phase=="historical" else binding["aggregate"]["resolver_sha256"]
                assert digest((repo/resolver).read_bytes())==expected
            if phase!="historical":
                install(config,profile(version));tree=runner_tree(config,env)
            runner=tree/"skills/sshx/scripts/run-codex-worker.sh"
            sha=digest(runner.read_bytes())
            assert sha==binding["runners"][version]
            if mode=="normal":
                override={"SSHX_PLUGIN_ROOT":str(old_profile.parent)} if phase=="historical" else {}
                rows,retained=capture(repo,work,inputs,phase,argsenv|override,sha)
                if phase!="historical":assert rows==state["historical"]["cases"]
            else:
                rows,retained=direct(runner,work,phase,argsenv,inputs)
                assert not (repo/dispatch).exists() and not (repo/"Meta/tools-release.json").exists()
            assert retained==(version=="57")
            state[phase]=dict(cases=rows,runner_sha256=sha,old_completed_retained=retained)
        assert config.read_bytes()==selected
        (out/"result.json").write_text(json.dumps(dict(mode=mode,revision=binding[mode],profile_sha256=digest(selected),results=state),indent=2)+"\n")
if __name__=="__main__":main()
