"""Measure both public FILEMAP entries at each reviewed registration change."""
import json
import os
from pathlib import Path
import platform
import subprocess

fixture = Path(__file__).resolve().parent
plan = json.loads((fixture / "binding.json").read_bytes())
host = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"]) / "cache-contract-registrations"
out.mkdir()
env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(host), "MISE_CEILING_PATHS": str(host.parent),
                    "MISE_ACTIVATE_AGGRESSIVE": "1", "PYTHONDONTWRITEBYTECODE": "1"}

def git(*args, **kwargs):
    return subprocess.check_output(["git", *args], **kwargs).decode().strip()

def measure(label, expected):
    assert not git("status", "--porcelain")
    assert not (host / "tools").exists() and not (host / "Meta/tools-release.json").exists()
    assert not list((host / "build/tools-releases").glob("*.tar.gz"))
    for target, argv in (("direct", ["make", "filemap-conform"]), ("registered", ["make", "ci-unit", "UNIT=filemap"])):
        proc = subprocess.run(argv, cwd=host, env=env, capture_output=True)
        (out / (label + "-" + target + ".stdout")).write_bytes(proc.stdout)
        (out / (label + "-" + target + ".stderr")).write_bytes(proc.stderr)
        lines = (proc.stdout + b"\n" + proc.stderr).splitlines()
        observed = sorted(line.decode() for line in lines if line.startswith(b"FILEMAP-"))
        assert not any(line.startswith(b"INFRASTRUCTURE_FAILURE") for line in lines)
        assert proc.returncode == 2 and observed == sorted(expected), (label,target,len(observed),len(expected))
    assert not git("status", "--porcelain")
    return len(expected)

assert git("rev-parse", "HEAD") == plan["original"]
git("update-ref", "refs/remotes/origin/dev", plan["base"])
from xml.etree import ElementTree
spec = json.loads((fixture / "repositoryconfiguration.json").read_bytes())
for item in plan["steps"]:
    git("apply", "--index", "--", str(fixture / (str(item["pr"]) + ".patch")))
    assert git("write-tree") == item["tree"]
    git("-c", "user.name=Qualification", "-c", "user.email=qualification@localhost",
        "commit", "-qm", "Apply previously qualified cache registration " + str(item["pr"]))
queue = json.loads((fixture/"queue.json").read_bytes())
assert git("rev-parse","HEAD^{tree}") == queue["previous_tree"]
git("apply","--index","--",str(fixture/"queue.patch"))
assert git("write-tree") == queue["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost",
    "commit","-qm","Replay the qualified contribution queue registration")
evidence = json.loads((fixture/"evidence.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == evidence["previous_tree"]
git("apply","--index","--",str(fixture/"evidence.patch"))
assert git("write-tree") == evidence["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Apply the released TestEvidence registration")
previous_step = json.loads((fixture/"configuration.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == previous_step["previous_tree"]
git("apply","--index","--",str(fixture/"configuration.patch"))
assert git("write-tree") == previous_step["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Apply the verified Configuration withdrawal")
prev = json.loads((fixture/"filemap.json").read_bytes())
assert git("rev-parse","HEAD^{tree}") == prev["previous_tree"]
git("apply","--index","--",str(fixture/"filemap.patch"))
assert git("write-tree") == prev["selected_tree"] == spec["predecessor_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the FileMap withdrawal")
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"repositoryconfiguration-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the adopted project test release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"repositoryconfiguration.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted RepositoryConfiguration registration removal")
spec=json.loads((fixture/"rules.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"rules-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the Rules release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"rules.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted Rules registration removal")
spec=json.loads((fixture/"engine.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"engine-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the Engine release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"engine.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted Engine registration removal")
spec=json.loads((fixture/"repositorycontract.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"repositorycontract-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the RepositoryContract release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"repositorycontract.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted RepositoryContract registration removal")
spec=json.loads((fixture/"resourceobservation.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"resourceobservation-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the ResourceObservation release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"resourceobservation.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted ResourceObservation registration removal")
spec=json.loads((fixture/"repositorytopology.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"repositorytopology-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the RepositoryTopology release")
assert git("rev-parse", "HEAD^{tree}") == spec["previous_tree"]
git("apply","--index","--",str(fixture/"repositorytopology.patch"))
assert git("write-tree") == spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the accepted RepositoryTopology registration removal")
spec=json.loads((fixture/"reportsupervisor.json").read_bytes())
assert git("rev-parse", "HEAD^{tree}") == spec["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"reportsupervisor-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree") == spec["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Select the ReportSupervisor release")
assert git("rev-parse","HEAD^{tree}")==spec["previous_tree"]
git("apply","--index","--",str(fixture/"reportsupervisor.patch"))
assert git("write-tree")==spec["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the ReportSupervisor withdrawal")
batch=json.loads((fixture/"four.json").read_bytes())
assert git("rev-parse","HEAD^{tree}")==batch["predecessor_tree"]
(host/"Meta/admission-test-project/mise.toml").write_bytes((fixture/"four-pin.toml").read_bytes())
git("add","--","Meta/admission-test-project/mise.toml")
assert git("write-tree")==batch["previous_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Use the released test package")
base=git("rev-parse","HEAD")

git("apply","--index","--",str(fixture/batch["states"]["selected"]["patch"]))
assert git("write-tree")==batch["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the measured 239-row tree")
batch=json.loads((fixture/"research.json").read_bytes())
base=git("rev-parse","HEAD")
assert git("rev-parse","HEAD^{tree}")==batch["predecessor_tree"]

git("apply","--index","--",str(fixture/batch["states"]["selected"]["patch"]))
assert git("write-tree")==batch["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the 234-row research withdrawal")
batch=json.loads((fixture/"oeis.json").read_bytes())
base=git("rev-parse","HEAD")
assert git("rev-parse","HEAD^{tree}")==batch["predecessor_tree"]

git("apply","--index","--",str(fixture/batch["states"]["selected"]["patch"]))
assert git("write-tree")==batch["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the 233-entry OEIS withdrawal")
batch=json.loads((fixture/"journals.json").read_bytes())
base=git("rev-parse","HEAD")
assert git("rev-parse","HEAD^{tree}")==batch["predecessor_tree"]
git("apply", "--index", "--", str(fixture/batch["states"]["selected"]["patch"]))
assert git("write-tree") == batch["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Replay the 231-entry screening withdrawal")
batch = json.loads((fixture/"research-fixtures.json").read_bytes())
base = git("rev-parse","HEAD")
assert git("rev-parse","HEAD^{tree}") == batch["predecessor_tree"]
git("apply", "--index", "--", str(fixture / batch["states"]["selected"]["patch"]))
assert git("write-tree") == batch["selected_tree"]
git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Use the accepted research fixture registrations")
spec = json.loads((fixture/"gap-census.json").read_bytes())
base = git("rev-parse","HEAD")
assert git("rev-parse","HEAD^{tree}") == spec["previous_tree"]
from hashlib import sha256
from tempfile import TemporaryDirectory
from urllib.request import urlopen
import shutil
import sys
states = {}
for label, state in spec["states"].items():
    git("checkout","--quiet","--detach",base)
    if state["patch"]:
        git("apply","--index","--",str(fixture/state["patch"]))
        git("-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Withdraw original Scribe coverage prefilter registration")
    assert git("rev-parse","HEAD^{tree}") == state["tree"]
    count = measure(label, state["diagnostics"])
    if label == "selected":
        with TemporaryDirectory() as directory:
            control = Path(directory)
            info = spec["gap"] | {"host":git("rev-parse","HEAD")}
            (control/"binding.json").write_text(json.dumps(info))
            for code in ("scribe_gap.sh","installed.sh"):
                shutil.copyfile(fixture/("gap-"+code),control/code)
            target = out/"selected-cover"
            subprocess.run([sys.executable,"-B",fixture/"gap-measure.py",host.parent/"gap-historical",host,
                            host.parent/"gap-theories",control,target],check=True,env=env)
            evidence = json.loads((target/"accepted.json").read_bytes())
            assert evidence["original"]["historic"]["missing"] == 226
            frozen = ["D5/S3/Analytic/GoldenEulerBeta","D5/S3/ObserverMemory/PrimePowerTensorTower"]
            hashes = {}
            for module in frozen:
                path = "Golden/Frozen/state/"+module+".lean.json"
                with urlopen("https://raw.githubusercontent.com/the-omega-institute/trureturing/"+info["consumer_sha"]+"/"+path,timeout=60) as source:
                    live = source.read()
                assert live == (host/path).read_bytes()
                hashes[path] = sha256(live).hexdigest()
            (target/"compared-frozen-shards.json").write_text(json.dumps(hashes,indent=2))
    assert not git("status","--porcelain")
    states[label] = dict(tree=state["tree"],count=count,cases={})
(out/"accepted.json").write_text(json.dumps(dict(arch=platform.machine(),states=states),indent=2))
