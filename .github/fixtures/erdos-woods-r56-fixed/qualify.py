"""Replay the commands from the original R56 report and its installed successor."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import shlex
import subprocess
import sys

host, previous, fixtures, out = (Path(arg).resolve() for arg in sys.argv[1:])
spec = json.loads((fixtures / "binding.json").read_bytes())
out.mkdir(exist_ok=True, parents=True)
guide = Path("tools/scripts/agent/openproblem/SCREENED-OUT-R52.md")
source = guide.with_name("erdos850.c")
pin = Path("Meta/tools-release.json")
profile = Path("Meta/erdos-woods/mise.toml")
program = "trureturing-erdos-woods"
prefix = f"mise -C {profile.parent} exec http:{program} -- {program}"
arguments = [["--steps", "2", "--limit", "2000"], ["--steps", "3", "--limit", "200000"]]
expected = [b"2 8\n6 48\n14 224\n30 960\n75 1215\n", b""]
sha = lambda data: sha256(data).hexdigest()


def section(text):
    first = text.index("## R56(")
    return text[first:text.index("\n## ",first)]


def run(args, root, env):
    return subprocess.run(args, cwd=root, env=env, capture_output=True, timeout=500)


def install(root, lock, asset, stage):
    assert json.loads((root / pin).read_bytes()) == lock
    tar = scratch / (stage+".tar.gz")
    with tar.open("wb") as output:
        subprocess.run(["gh","api","--allow-escape-sequences","-H","Accept: application/octet-stream",
                        f"repos/the-omega-institute/trureturing-tools/releases/assets/{asset}"], stdout=output, check=True)
    assert sha(tar.read_bytes()) == lock["sha256"] and not (root/"tools").exists()
    result = run([sys.executable, "-I", "-B", root/".github/scripts/install-tools.py","--archive",tar],root,os.environ)
    (out/(stage+"-install.log")).write_bytes(result.stdout+result.stderr)
    assert result.returncode == 0 and (root/"tools/.release-sha256").read_text().strip()==lock["sha256"]
    assert sha((root/source).read_bytes()) == spec["c_sha"]
    return (root/guide).read_bytes()


with TemporaryDirectory(prefix="r56-") as tmp:
    scratch = Path(tmp)
    old = install(previous,spec["previous"],spec["old_asset"],"original")
    new = install(host,spec["selected"],spec["new_asset"],"ordinary")
    assert sha(old)==spec["old_guide"] and sha(new)==spec["new_guide"]
    assert "`erdos850.c`" in section(old.decode()) and "4,294,967,293" in section(old.decode())
    cmds = [shlex.split(l) for l in section(new.decode()).splitlines() if l.startswith(prefix+" ")]
    assert cmds==[shlex.split(prefix)+a for a in arguments]
    (out/"installed-guide.md").write_bytes(new)
    directions = (host/"docs/reports/README.md").read_text()
    assert prefix+" --steps 2 --limit 2000" in directions and "`--steps 3 --limit 200000`" in directions
    assert spec["preview"]["source_sha"]+"/"+str(guide) in directions
    active = (host/profile).read_bytes()
    assert sha(active)==spec["profile"]
    states, binaries = {}, {}
    for stage in ("original","archived","ordinary","independent","withdrawn","restored"):
        root = previous if stage=="original" else host
        env = os.environ | {f"MISE_{key}_DIR":str(scratch/stage/key.lower()) for key in ("DATA","CACHE","STATE","CONFIG")}
        env.update(MISE_TRUSTED_CONFIG_PATHS=str(root),MISE_CEILING_PATHS=str(root.parent),
                   MISE_YES="1",MISE_QUIET="1",MISE_ACTIVATE_AGGRESSIVE="1")
        if stage=="independent":
            (host/pin).unlink()
            for p in (host/"tools",host/"build/tools-releases"):
                if p.exists():p.rename(scratch/("removed-"+p.name))
            assert not (host/source).exists() and not (host/guide).exists()
        if stage=="withdrawn":
            (host/profile).unlink()
            env["MISE_OFFLINE"]="1"
        if stage=="restored":
            (host/profile).write_bytes(active)
        if stage in ("original","archived"):
            binary = scratch/(stage+"-c")
            subprocess.run(["cc","-O3",root/source,"-o",binary],check=True)
            commands = [[str(binary)]+args for args in arguments]
        else:
            commands=cmds
        states[stage]=[]
        folder=out/stage
        folder.mkdir()
        for n,argv in enumerate(commands):
            result=run(argv,root,env)
            for stream in ("stdout","stderr"):
                (folder/f"{n}.{stream}").write_bytes(getattr(result,stream))
            assert (result.returncode!=0)==(stage=="withdrawn"),(stage,argv,result.stderr[-3000:])
            if stage=="withdrawn":
                assert not result.stdout and result.stderr
            else:
                assert expected[n]==result.stdout
                exact = f"ladder k=2 limit=2000: ok (5 pairs)\nreached={arguments[n][-1]} steps={arguments[n][1]} pairs={5 if n==0 else 0} peak_rss_kb="
                assert re.fullmatch(re.escape(exact)+r"[1-9][0-9]*\n",result.stderr.decode()),result.stderr
            states[stage].append(dict(exit=result.returncode,stdout=sha(result.stdout),stderr=sha(result.stderr)))
        if stage in ("ordinary","independent","restored"):
            path = run(["mise","-C",str(host/profile.parent),"which","--tool","http:"+program,program],host,env)
            assert path.returncode==0,path.stderr
            binaries[stage]=sha(Path(path.stdout.decode().strip()).read_bytes())
            assert binaries[stage] in spec["release"]["binaries"].values()
    assert len(set(binaries.values()))==1
    assert subprocess.check_output(["git","-C",host,"rev-parse","HEAD"],text=True).strip()==spec["head"]
    (out/"accepted.json").write_text(json.dumps(dict(head=spec["head"],states=states,binaries=binaries),indent=2)+"\n")
