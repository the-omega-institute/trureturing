"""Run the installed --codex entry outside the subject checkout on a hosted ARM runner."""
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tomllib

sys.path.insert(0,str(Path(__file__).resolve().parent))
from install_search import controls,contract,host,out,work,environment,git,put,install,digest,pin,wrapper,renderer

adapter=wrapper.parent/"briefgen/codex_search.py"
caller=work/"outside checkout"
caller.mkdir()
scratch=caller/"relative session"
briefs=scratch/"briefs"
put(briefs/"mathdb-access-block.md","\nread the Ω fixture 🐈\n".encode())
put(caller/"exclude Ω.md","previously assessed Ω\n".encode())
put(work/"shims/gh",(controls/"recorded_issues.py").read_bytes(),0o755)


def main():
    base,head=contract["base"],contract["head"]
    assert platform.machine() in ("arm64","aarch64") and git("rev-parse","HEAD").decode().strip()==head
    assert git("diff","--name-only",base,head).decode().splitlines()==["Meta/tools-release.json"]
    origin=git("remote","get-url","origin").decode().strip()
    git("update-ref","refs/heads/dev",base)
    git("update-ref","refs/remotes/origin/dev",base)
    env=environment|dict(PATH=str(work/"shims")+os.pathsep+environment["PATH"],SYSTEM_GH=shutil.which("gh"),
        GIT_CONFIG_COUNT="1",GIT_CONFIG_KEY_0="url."+str(host)+".insteadOf",GIT_CONFIG_VALUE_0=origin,
        OP_SCRATCH="relative session",OP_CODEX_EXCLUSIONS="exclude Ω.md",OP_SEARCH_WORKTREE="detached checkout",
        OP_SEARCH_OUTPUT_DIR="result folder",OP_NAME_PREFIX="codex-",BRIEF_QUERIES=str(controls))
    states,installs={},{}
    def tracks(label,expected):
        states[label]={}
        for track,args in (("deep",[]),("quick",["quick","2611-2612"])):
            target=briefs/"codex-search-A-r01.md"
            target.unlink(missing_ok=True)
            run=subprocess.run(["bash",wrapper,"--codex","A","01",*args],cwd=caller,env=env,capture_output=True,timeout=300)
            for stream in ("stdout","stderr"):
                (out/f"{label}-{track}.{stream}").write_bytes(getattr(run,stream))
            assert run.returncode==expected,(label,track,run.returncode,run.stderr[-900:])
            if expected:
                assert not target.exists() and b"codex_search.py" in run.stderr
                states[label][track]=dict(exit=expected)
                continue
            raw=target.read_bytes()
            count=len(raw.decode())
            assert run.stdout==f"{target} {count}\n".encode() and "read the Ω fixture 🐈".encode() in raw
            assert track=="quick" or "previously assessed Ω".encode() in raw
            if label!="original":
                assert raw==(out/f"original-{track}.md").read_bytes()
            (out/f"{label}-{track}.md").write_bytes(raw)
            states[label][track]=dict(exit=0,bytes=len(raw),codepoints=count,markdown=digest(raw))
    installs["original"]=install("original",base,contract["previous"],entry=wrapper)
    preserved=adapter.read_bytes()
    tracks("original",0)
    adapter.unlink()
    tracks("original-withdrawn",2)
    put(adapter,preserved,0o755)
    installs["selected"]=install("selected",head,contract["new"],entry=wrapper)
    assert installs["selected"]["script"]!=installs["original"]["script"] and adapter.read_bytes()==preserved
    profile=renderer.read_bytes()
    old=profile.split(b'[tools."http:trureturing-scribe-search-brief"]',1)[0]
    assert set(tomllib.loads(old.decode())["tools"])=={"http:trureturing-search-brief"}
    assert len(tomllib.loads(profile.decode())["tools"])==2
    adapter.unlink()
    tracks("selected",0)
    put(adapter,preserved,0o755)
    put(renderer,old)
    tracks("rollback",0)
    put(renderer,profile)
    adapter.unlink()
    tracks("restored",0)
    put(adapter,preserved,0o755)
    assert not git("status","--porcelain")
    assert states["original"]==states["selected"]==states["rollback"]==states["restored"]
    (out/"result.json").write_text(json.dumps(dict(controller=os.environ["GITHUB_SHA"],contract=contract,
        platform=platform.machine(),installs=installs,states=states,profile=digest(profile),rollback_profile=digest(old)),indent=2)+"\n")

if __name__=="__main__":
    main()
