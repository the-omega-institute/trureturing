"""Read both actual mathematical modules through the ordinary, pinned compiler interfaces."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

host, key, path = sys.argv[1:]
host, out = Path(host).resolve(), Path(path).resolve()
out.mkdir(parents=True)
spec = json.loads(Path(__file__).with_name("historical.json").read_bytes())[key]
env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS":str(host), "MISE_CEILING_PATHS":str(host.parent),
                    "MISE_ACTIVATE_AGGRESSIVE":"1","PYTHONDONTWRITEBYTECODE":"1"}


def run(label, argv, query=None):
    with (out/(label+".stdout")).open("wb") as stdout, (out/(label+".stderr")).open("wb") as stderr:
        result=subprocess.run(argv,cwd=host,env=env,input=query,stdout=stdout,stderr=stderr)
    assert result.returncode==0,(label,result.returncode,(out/(label+".stderr")).read_bytes()[-2000:])
    return (out/(label+".stdout")).read_bytes()


assert run("revision",["git","rev-parse","HEAD"]).decode().strip()==spec["head"]
pin=json.loads((host/"Meta/tools-release.json").read_bytes())
assert pin["source_sha"]==spec["pin"]["tools_source"] and pin["sha256"]==spec["pin"]["archive"]
assert not (host/"tools").exists()
run("install",[sys.executable,"-I","-B",host/".github/scripts/install-tools.py"])
assert (host/"tools/.release-sha256").read_text().strip()==pin["sha256"]
subjects=spec["subjects"]
imports=sorted({target for s in subjects.values() for target in s["imports"]})
run("mathlib",["lake","exe","cache","get",*imports])
for s in subjects.values():
    assert sha256((host/(s["module"].replace(".","/")+".lean")).read_bytes()).hexdigest()==s["source"]
modules=[s["module"] for s in subjects.values()]
query=dict(revision=spec["head"],domain=dict(complete=True,modules=modules),targets=[m+".result" for m in modules])
# The direct Tools target can be called after the host's registered Reg setup.
run("install-reg",["make","install-reg-interface"])
reg_config=host/".config/mise/conf.d"
for key,binary in (("TRURETURING_REG_MANIFEST","trureturing-reg-manifest"),
                   ("TRURETURING_INTERFACE_INVENTORY","trureturing-interface-inventory")):
    args=["env","MISE_OVERRIDE_CONFIG_FILENAMES=reg-interface.toml",
          "MISE_CEILING_PATHS="+str(reg_config.parent),"mise","-C",str(reg_config),"which",
          binary,"--tool","http:trureturing-interface-inventory"]
    resolved=Path(run("resolve-"+binary,args).decode().strip())
    assert resolved.is_absolute() and resolved.is_file() and "shims" not in resolved.parts
    env[key]=str(resolved)
raw=run("installed-dependencies",["make","-s","-C","tools","compiled-dependencies"],json.dumps(query).encode())
deps=json.loads(raw)
assert deps["domain"]==query["domain"] and deps["schema"]=="compiled-dependencies-v1" and deps["revision"]==spec["head"]
assert deps["complete"] and not deps["gaps"] and deps["acquisition"]["status"]=="built"
run("prepare-report",["make","lean-report-prepare","LEAN_TARGETS="+" ".join(modules)])
# This ordinary checkout prepares the native workspace but selects the archived
# .NET producer for direct report consumption. Build the installed archive's
# same project used by the ordinary Scribe entry on this revision.
project=host/"tools/StrataLint.Lean/StrataLint.Lean.csproj"
dll=project.parent/"bin/Release/net10.0/StrataLint.Lean.dll"
if not dll.is_file():
    run("build-selected-producer",["dotnet","build",project,"-c","Release","--nologo"])
assert dll.is_file()
run("installed-report",["make","lean-report-scoped","LEAN_TARGETS="+" ".join(modules)])
report=host/".lake/build/stratalint/scoped-lean-report.json"
assert report.is_file()
(out/"report.json").write_bytes(report.read_bytes())
current=json.loads(report.read_bytes())
def declare(row):
    full=row["user_name"].removeprefix(row["module"]+".")
    return full+" (private)" if row["private"] else full

rows={r["name"]:r for r in deps["declarations"]}
summary={}
for number,s in subjects.items():
    module=s["module"]
    proof_file=out/(number+"-proof.json")
    run(number+"-old",["bash","tools/scripts/agent/deposit-evidence/proof-edges.sh",str(host),module,str(proof_file)])
    proof=json.loads(proof_file.read_bytes())
    own={name:r for name,r in rows.items() if r["module"]==module}
    public={declare(r):r for r in own.values() if not r["internal"]}
    def immediate(r):
        return {v for k in ("type","value") for v in (r[k]["forward"]["direct"] if r[k]["forward"] is not None else [])}
    def internal_edges(root):
        seen=set();pending=list(immediate(root));edges=set()
        while pending:
            n=pending.pop()
            if n in seen or n==root["name"] or n not in own:continue
            seen.add(n)
            if own[n]["internal"]:pending.extend(immediate(own[n]))
            else:edges.add(declare(own[n]))
        return sorted(edges)
    all_old=set(proof["kinds"])
    changes={}
    for name,r in public.items():
        if name not in all_old:continue
        before=sorted(proof["edges"][name]);after=internal_edges(r)
        if before!=after:changes[name]=dict(old=before,published=after)
    assert all(n in public for n in s["authored"]) and "result" in changes.keys()|public.keys()
    summary[number]=dict(module=module,original_hash=s["original"],current_hash=sha256(proof_file.read_bytes()).hexdigest(),
        old_nonaux=len(all_old),published_nonaux=len(public),private_public_set_diff=sorted(all_old^public.keys()),
        different_edges=changes,remaining_equal=len(all_old & public.keys())-len(changes),
        row_keys=sorted(own[module+".result"]),report_root_keys=sorted(current))
(out/"comparison.json").write_text(json.dumps(summary,sort_keys=True,indent=2)+"\n")
(out/"accepted.json").write_text(json.dumps(dict(revision=spec["head"],pin=pin["sha256"],
    comparison=sha256((out/"comparison.json").read_bytes()).hexdigest()),indent=2)+"\n")
