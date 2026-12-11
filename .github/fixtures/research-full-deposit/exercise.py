"""Run the actual selected Make entry with the historical Chebyshev module and a private origin."""
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess

def exercise(host, out, reference, rollback_profile, archive_paths):
    host=Path(host).resolve()
    out=Path(out).resolve()
    out.mkdir(exist_ok=True,parents=True)
    def git(*args): return subprocess.check_output(["git","-C",host,*args],text=True).strip()
    assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
    git("config","user.name","Research qualification");git("config","user.email","research-qualification@localhost")
    head=git("rev-parse","HEAD")
    tree=git("rev-parse","HEAD^{tree}")
    branch="research-verified-deposit"
    bare=Path(os.environ["RUNNER_TEMP"])/"private-deposit-origin.git"
    subprocess.run(["git","clone","--bare","--shared",host,bare],check=True)
    subprocess.run(["git","-C",bare,"update-ref","refs/heads/dev",head],check=True)
    git("remote","set-url","origin",str(bare))
    assert Path(git("remote","get-url","--push","origin")).resolve()==bare
    git("switch","-c",branch)
    stem="D5/S3/Analytic/Chebyshev/PositivityThreshold"
    state="Golden/Frozen/state/"+stem+".lean.json"
    source="Blueprint/"+stem+".scribe.cs"
    mirror="Blueprint/"+stem+".md"
    git("rm","--",state);git("commit","-qm","Reproduce the research module before its first freeze")
    before=git("rev-parse","HEAD")
    cfg=host/"Meta/research-worktree/mise.toml"
    original=cfg.read_bytes()
    paths=out/"scope.paths";paths.write_bytes(source.encode()+b"\0")
    trailer=out/"trailer.txt";trailer.write_text("Research-Input: Chebyshev positivity threshold\n")
    env=os.environ|dict(BASE=head,PATHS=str(paths),VSLANG="1033",DOTNET_CLI_UI_LANGUAGE="en-US",MISE_TRUSTED_CONFIG_PATHS=str(host))
    for key in ("OP_BASE_GIT","OP_BASE_MISE","TRURETURING_REG_MANIFEST","TRURETURING_INTERFACE_INVENTORY","TRURETURING_REG_CONFIG_DIR"):
        env.pop(key,None)
    args=["make","--no-print-directory","research-deposit","RESEARCH_MODULE="+stem,"RESEARCH_BRANCH="+branch,
          "RESEARCH_TITLE=Reproduce the historical Chebyshev deposit","RESEARCH_TRAILER="+str(trailer)]
    cfg.write_bytes(Path(rollback_profile).read_bytes())
    failure=subprocess.run(args,cwd=host,env=env,capture_output=True)
    for stream in ("stdout","stderr"):(out/("rollback."+stream)).write_bytes(getattr(failure,stream))
    assert failure.returncode==2 and b"LAND_ABORT_FOREIGN_CLONE" in failure.stdout and b"BASE_CHECK_PROVIDER_FAILED" in failure.stderr
    assert git("rev-parse","HEAD")==before and not (host/state).exists()
    cfg.write_bytes(original)
    old=b"The question treated here is for which s";new=b"The question addressed here is for which s"
    prose=(host/source).read_bytes();md=(host/mirror).read_bytes()
    assert prose.count(old)==md.count(old)==1
    (host/source).write_bytes(prose.replace(old,new))
    start_logs={p for p in Path("/tmp").glob("op-land-*.log")}
    proc=subprocess.run(args,cwd=host,env=env,capture_output=True)
    for stream in ("stdout","stderr"):(out/("deposit."+stream)).write_bytes(getattr(proc,stream))
    for path in Path("/tmp").glob("op-land-*.log"):
        if path not in start_logs:(out/path.name).write_bytes(path.read_bytes())
    stages={k.decode():int(v) for k,v in re.findall(rb"^([A-Z_0-9]+_EXIT)=(\d+)",proc.stdout,re.M)}
    assert proc.returncode==0 and stages==reference["expected"]["stages"],(proc.returncode,stages,proc.stderr[-700:])
    assert b"BASE_CHECK_OK" in proc.stdout and (b"ACCEPTED_STATE="+state.encode()) in proc.stdout
    assert git("rev-parse","HEAD^")==before
    after=git("rev-parse","HEAD")
    assert subprocess.check_output(["git","-C",bare,"rev-parse","refs/heads/"+branch],text=True).strip()==after
    assert set(git("diff","--name-only",before,after).splitlines())=={state,source,mirror}
    assert git("log","-1","--format=%B").endswith(trailer.read_text().strip())
    digest=lambda path:sha256((host/path).read_bytes()).hexdigest()
    assert digest(state)==reference["expected"]["state"] and digest(mirror)==reference["expected"]["mirror"]
    assert (host/mirror).read_bytes()==md.replace(old,new) and json.loads((host/state).read_bytes())["statement_id"]
    stored = {str(item.relative_to(host)):sha256(item.read_bytes()).hexdigest()
              for item in sorted((host/"tools").rglob("*")) if item.is_file()}
    cache = host/"build/tools-releases"
    cache_files = sorted(str(p.relative_to(cache)) for p in cache.rglob("*") if p.is_file())
    evidence = dict(remaining=stored, cache_files=cache_files, archived_files=len(archive_paths))
    (out/"remaining-tools.json").write_text(json.dumps(evidence,indent=2)+"\n")
    assert not (host/"Meta/tools-release.json").exists() and not (host/"tools/.release-sha256").exists()
    overlapping = sorted(set(stored).intersection(archive_paths))
    declared = {}
    for profile in ("Meta/report-prepare-workspace", "Meta/scoped-report-workspace"):
        package = Path(subprocess.check_output([
            "mise", "-C", str(host/profile), "where", "http:trureturing-compiled-judge-runtime"
        ], env=env, text=True).strip())
        assert not package.resolve().is_relative_to(host)
        for name in overlapping:
            item = package/name
            if item.is_file():
                declared.setdefault(name, []).append(sha256(item.read_bytes()).hexdigest())
    assert all(stored[name] in declared.get(name, []) for name in overlapping), evidence
    bundle_only = {
        "tools/StrataLint.Cli/StrataLint.Cli.csproj", "tools/scripts/agent/openproblem/op-land.sh",
        "tools/.release-sha256", "tools/Makefile", "tools/LICENSE"
    }
    assert not bundle_only.intersection(stored) and set(cache_files) <= {"install.lock"}, evidence
    evidence["runtime_members"] = {name: stored[name] for name in overlapping}
    (out/"remaining-tools.json").write_text(json.dumps(evidence, indent=2) + "\n")


    data=dict(tree=tree,source=head,stages=stages,head=after,parent=before,remote=after,state=digest(state),markdown=digest(mirror),
              worktree_rollback=failure.returncode, command_profile=digest("Meta/research-deposit/mise.toml"))
    (out/"verified.json").write_text(json.dumps(data,indent=2)+"\n")
    return data
