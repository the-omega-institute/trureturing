"""Replay the submitted Omega job body and retain its unmodified planning outputs."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import textwrap

root = Path.cwd()
mode = os.environ["OMEGA_MODE"]
cfg = json.loads(os.environ["OMEGA_INPUT"])
revision = os.environ["HOST_REVISION"]
results = Path(os.environ["RUNNER_TEMP"]) / "omega-qualification"
results.mkdir(exist_ok=True)
env = os.environ | {"PYTHONDONTWRITEBYTECODE": "1", "GITHUB_WORKSPACE": str(root)}
workflow = Path(".github/workflows/ci-current.yml").read_text()
planner = workflow.split("\n  omega-plan:\n", 1)[1].split("\n  omega-wave", 1)[0]
plan = planner.split("      - id: plan\n", 1)[1].split("        run: |\n", 1)[1].split("\n      - ", 1)[0]
body = textwrap.dedent(plan)
assert 'omega-ci-workers.py plan' in body
profile = Path(".config/mise/conf.d/reg-interface.toml")
cases = {}
def run(command, label, extra=None):
    row = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env | (extra or {}))
    (results/(label+".log")).write_bytes(row.stdout)
    if row.returncode:
        print(label,row.returncode,row.stdout[-1800:].decode(errors="replace"),flush=True)
    return row

def absent():
    assert not any(Path(x).exists() for x in ("tools", "build/tools-releases", "Meta/tools-release.json"))

def main():
    assert subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() == revision
    released = profile.read_text().splitlines()
    assert ("0.1.0-alpha.4" if mode=="inspector-previous" else "0.1.0-alpha.5") in "\n".join(released)
    legacy = "      - name: Install the pinned tools release\n        run: python3 .github/scripts/install-tools.py\n"
    assert (legacy in planner) == (mode in ("historical","withdrawn"))
    if mode not in ("historical","selected"):
        absent()
    if legacy in planner:
        result = run(["python3",".github/scripts/install-tools.py"],"bootstrap")
        if mode=="withdrawn":
            assert result.returncode == 1 and b"Meta/tools-release.json" in result.stdout
            absent()
            return dict(bootstrap=1)
        assert result.returncode==0 and Path("tools").is_dir()
    provider="      - name: Provide the registered Omega compiler worker inputs\n"
    if mode not in ("historical","selected","withdrawn"):
        block=planner.split(provider,1)[1].split("\n      - ",1)[0].split("        run: |\n",1)[1]
        status=run(["bash","-e","-o","pipefail","-c",textwrap.dedent(block)],"worker-materials")
        assert status.returncode==0
        source=subprocess.check_output(["mise","-C","Meta/inspector-manifests","where","http:trureturing-compiled-judge-runtime"],env=env,text=True).strip()
        listed=sorted(Path("tools/scripts").iterdir())
        assert set(p.name for p in listed)=={"maintenance_log.py","worktree"}
        for p in listed: assert p.is_symlink() and p.resolve(strict=True)==(Path(source)/p).resolve(strict=True)
    for name, changed in [("readme","README.md"),("d5","D5/S3/Arith/EuclidLemma.lean"),("reg","Reg/Support/DependentFamily.lean"),("invalid","Reg/Support/DependentFamily.lean")]:
        work = results/name
        work.mkdir()
        (work/"changed-paths").write_bytes(changed.encode()+b"\0")
        goutput = work/"actions-output.txt"
        variables = {"RUNNER_TEMP":str(work),"GITHUB_OUTPUT":str(goutput),"CI_EXPECTED_BASE":cfg["base"]}
        regconfig = Path("Reg/lakefile.toml")
        original = regconfig.read_bytes()
        if name=="invalid": regconfig.write_text("[invalid\n")
        try: result = run(["bash","-e","-o","pipefail","-c",body], name, variables)
        finally:
            if name=="invalid": regconfig.write_bytes(original)
        cases[name]={"exit":result.returncode}
        if result.returncode:
            assert name=="invalid" or mode=="inspector-previous", (name,mode,result.returncode)
            continue
        assert name!="invalid" or mode=="inspector-previous",(name,result.stdout[-500:])
        folder=work/"omega-plan"
        raw=json.loads((folder/"plan.json").read_bytes())
        units=raw["compiler_dag"]["units"]
        workers=json.loads((folder/"workers.json").read_bytes())
        assert bool(units)==bool(workers)==(name!="readme")
        assert set(k for w in workers.values() for k in w["keys"])==set(units)
        assert sum(len(w["keys"]) for w in workers.values())==len(units)
        scope=json.loads((folder/"scope.json").read_bytes())
        targets=(folder/"targets.txt").read_text().splitlines()
        assert scope["consumers"]==targets and bool(targets)==bool(units)
        ident={key:(row["kind"],row["backend"],row["module"],row["source"]) for key,row in units.items()}
        assert len(set(ident.values()))==len(ident)
        dag=sorted([[ident[k],sorted(ident[parent] for parent in row["deps"])] for k,row in units.items()])
        canonical=lambda obj:hashlib.sha256(json.dumps(obj,sort_keys=True,separators=(",",":")).encode()).hexdigest()
        assigned={k: sorted(ident[u] for u in w["keys"]) for k,w in workers.items()}
        cases[name].update(units=len(units),workers=len(workers),scope=canonical(scope),targets=canonical(targets),
           dag=canonical(dag),assignment=canonical(assigned),contexts=sorted(set(str(u["context"][3]) for u in units.values())),
           plan=hashlib.sha256((folder/"plan.json").read_bytes()).hexdigest(),seconds=sum(w["seconds"] for w in workers.values()))
        print(name,cases[name],flush=True)
    if mode not in ("historical","selected"):
        assert not Path("Meta/tools-release.json").exists() and not Path("build/tools-releases").exists()
    return dict(bootstrap=0)
record = main()
(results/"results.json").write_text(json.dumps(dict(mode=mode,revision=revision,base=cfg["base"],profile=profile.read_text().splitlines()[0],cases=cases,**record),indent=2)+"\n")
