"""Replay the documented validation on a clean retirement checkout and its parent."""
from pathlib import Path
import hashlib
import json
import os
import platform
import re
import subprocess

out = Path(os.environ["RUNNER_TEMP"]) / "managed-build-results"
out.mkdir()
repo = Path.cwd()
def read(*args):
    return subprocess.check_output(args, text=True).strip()

def run(name, *args):
    with (out / (name + ".log")).open("wb") as log:
        return subprocess.run(args, stdout=log, stderr=subprocess.STDOUT).returncode

base, retired = os.environ["HOST_BASE"], os.environ["HOST_RETIRED"]
assert read("git", "rev-parse", "HEAD") == retired
assert read("git", "diff", "--name-only", base, retired) == "Meta/tools-release.json"
doc = Path("skills/codex-formalize/SKILL.md").read_text()
cmd, = [s for s in doc.splitlines() if s.startswith("pwd -P && git rev-parse") and "make -C tools dotnet" in s]
assert not Path("tools").exists()
obs = dict(base=base, retired=retired, sdk=read("dotnet", "--version"), platform=platform.system(), command=cmd)
def save():
    (out / "results.json").write_text(json.dumps(obs, indent=2) + "\n")

obs["retired_exit"] = run("retired", "/bin/sh", "-c", cmd)
assert obs["retired_exit"] != 0 and not Path("tools").exists()
assert not list(Path("build/tools-releases").glob("*.tar.gz"))
save()
read("git", "switch", "--quiet", "--detach", base)
subprocess.run(["make","install-tools"],check=True)
pin=json.loads(Path("Meta/tools-release.json").read_bytes())
archive=Path("build/tools-releases",pin["sha256"]+".tar.gz")
assert hashlib.sha256(archive.read_bytes()).hexdigest()==pin["sha256"]
obs["historical_pin"]=pin
sln=Path("tools/StrataLint.sln")
obs["solution_present"]=sln.is_file()
entries={}
if sln.is_file():
    projects=re.findall(r'^Project\("[^"]+"\) = "[^"]+", "([^"]+\.csproj)"',sln.read_text(encoding="utf-8-sig"),re.M)
    assert projects and len(projects)==len(set(projects))
    for path in projects:
        file=Path("tools",path.replace(chr(92),"/"))
        entries[file.as_posix()]=dict(historical_project=file.is_file(), own_lock=(file.parent/"packages.lock.json").is_file())
obs["projects"]=entries
save()
obs["historical_exit"]=run("historical","/bin/sh","-c",cmd)
registry={p["path"]:p for p in json.loads(Path("Meta/engineering-projects.json").read_bytes())["projects"]}
for key,entry in entries.items():
    p=Path(key)
    declared=registry.get(key)
    entry["role"]=declared["role"] if declared else None
    if declared:
        dll=p.parent/"bin/Release/net10.0"/(declared["assembly"]+".dll")
        entry["historical_dll_sha256"]=hashlib.sha256(dll.read_bytes()).hexdigest() if dll.exists() else None
save()
profiles=[
    ("Meta/formalization-capacity", "trureturing-admission"),
    ("Meta/local-gate", "trureturing-scribe-lean-inputs"),
    ("Meta/lean-build-workspace", "trureturing-compiled-judge-runtime"),
    ("Meta/filemap-producer", "trureturing-scribe-filemap"),
    ("Meta/scribe-emit", "trureturing-scribe"),
]
obs["package_projects"]={}
for profile, binary in profiles:
    subprocess.run(["mise","-C",profile,"install","http:"+binary],check=True)
    prefix=Path(read("mise","-C",profile,"where","http:"+binary))
    assert prefix.is_dir()
    paths={p.relative_to(prefix).as_posix() for p in prefix.rglob("*.csproj")}
    obs["package_projects"][profile]={
        "binary":binary,"project_paths":sorted(paths),"in_solution":sorted(entries.keys() & paths),
        "solutions":sorted(p.relative_to(prefix).as_posix() for p in prefix.rglob("*.sln"))
    }
    save()
print(f"{len(entries)} registered solution projects; historical exit {obs['historical_exit']}, retired exit {obs['retired_exit']}",flush=True)
