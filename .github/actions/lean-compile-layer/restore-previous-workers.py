"""Verify and install the interrupted workers' checkpoints on the original compiler checkout."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import zipfile

here = Path(__file__).resolve().parent
catalog = json.loads((here / "exclusive-inputs.json").read_bytes())
stage = os.environ["STAGE"]
repo = os.environ["GITHUB_REPOSITORY"]
git = lambda *args: subprocess.check_output(["git", *args])
sha = lambda data: hashlib.sha256(data).hexdigest()
def api(path):
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{repo}/{path}"]))

assert stage in "0123" and len(stage) == 1
assert (repo, git("rev-parse", "HEAD").decode().strip()) == (catalog["repository"], catalog["head"])
assert os.environ["GITHUB_REF_NAME"] == catalog["consumer"] and os.environ["RUNNER_ARCH"] == "ARM64"
assert os.environ["GITHUB_REF_PROTECTED"] == "true" and os.environ["RUNNER_OS"] == "Linux"
assert not os.environ.get("LEAN_LAYER_TARGETS", "").strip()
rows = catalog["workers"][stage]
assert len(rows) == len({r["id"] for r in rows})
source_identity = {
    "GITHUB_REF": "refs/heads/" + catalog["issuer"], "GITHUB_SHA": catalog["head"],
    "GITHUB_RUN_ID": str(catalog["run"]), "GITHUB_REPOSITORY": repo,
    "RUNNER_OS": "Linux", "RUNNER_ARCH": "ARM64"
}
seeds = {
    "PROJECT_SEED": sha(json.dumps([catalog["head"], stage, []], separators=(",", ":")).encode()),
    "DEPENDENCY_SEED": sha(git("ls-tree", "HEAD", "--", "lean-toolchain", "lake-manifest.json"))
}
with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as session:
    for item in rows:
        info = api(f"actions/artifacts/{item['id']}")
        owner = info["workflow_run"]
        assert not info["expired"] and all(info[k] == item[k] for k in ("id", "name", "size_in_bytes", "digest"))
        assert (owner["id"], owner["head_sha"], owner["head_branch"]) == (catalog["run"], catalog["head"], catalog["issuer"])
        assert owner["repository_id"] == owner["head_repository_id"] == int(os.environ["GITHUB_REPOSITORY_ID"])
        assert re.fullmatch(f"lean-compile-progress-{catalog['run']}-{stage}-[78]-[1-9][0-9]*", item["name"])
        with tempfile.TemporaryDirectory(dir=session) as scratch:
            p = Path(scratch)
            archive = p / "github.zip"
            with archive.open("xb") as dest:
                subprocess.run(["gh", "api", "--allow-escape-sequences", f"repos/{repo}/actions/artifacts/{item['id']}/zip"], stdout=dest, check=True)
            with archive.open("rb") as src:
                assert "sha256:" + hashlib.file_digest(src, "sha256").hexdigest() == item["digest"]
            assert archive.stat().st_size == item["size_in_bytes"]
            with zipfile.ZipFile(archive) as package:
                assert sorted(package.namelist()) == ["manifest.json", "outputs.tar.gz"] and package.getinfo("manifest.json").file_size <= 65536
                meta = package.read("manifest.json")
                manifest = json.loads(meta)
                assert manifest["identity"] == source_identity and manifest["seeds"] == seeds and manifest["files"] > 0
                (p / "manifest.json").write_bytes(meta)
                with package.open("outputs.tar.gz") as src, (p / "outputs.tar.gz").open("xb") as target:
                    shutil.copyfileobj(src, target)
            archive.unlink()
            restored = subprocess.check_output(["python3", "-B", ".github/actions/lean-report-compile-checkpoint/progress.py", "restore", p],
                                               env=os.environ | seeds | source_identity, text=True)
            assert re.search(r"LEAN_REPORT_PROGRESS restored=" + str(manifest["files"]) + r" bytes=[1-9][0-9]*", restored), restored
            print("LEAN_EXCLUSIVE_RECOVERY", json.dumps({"stage":stage,"id":item["id"],"files":manifest["files"],"digest":item["digest"]}), flush=True)

assert stage=='0'
supplement=catalog['supplement']
source_identity.update(GITHUB_REF='refs/heads/'+supplement['issuer'],GITHUB_RUN_ID=str(supplement['run']),GITHUB_SHA=supplement['head'])
with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as session:
    for item in supplement["items"]:
        info = api(f"actions/artifacts/{item['id']}")
        owner = info["workflow_run"]
        assert not info["expired"] and all(info[k] == item[k] for k in ("id", "name", "size_in_bytes", "digest"))
        assert (owner["id"], owner["head_sha"], owner["head_branch"]) == (supplement["run"], supplement["head"], supplement["issuer"])
        assert owner["repository_id"] == owner["head_repository_id"] == int(os.environ["GITHUB_REPOSITORY_ID"])
        assert re.fullmatch(f"lean-compile-progress-{supplement['run']}-{stage}-[1-9][0-9]*-[1-9][0-9]*", item["name"])
        with tempfile.TemporaryDirectory(dir=session) as scratch:
            p = Path(scratch)
            archive = p / "github.zip"
            with archive.open("xb") as dest:
                subprocess.run(["gh", "api", "--allow-escape-sequences", f"repos/{repo}/actions/artifacts/{item['id']}/zip"], stdout=dest, check=True)
            with archive.open("rb") as src:
                assert "sha256:" + hashlib.file_digest(src, "sha256").hexdigest() == item["digest"]
            assert archive.stat().st_size == item["size_in_bytes"]
            with zipfile.ZipFile(archive) as package:
                assert sorted(package.namelist()) == ["manifest.json", "outputs.tar.gz"] and package.getinfo("manifest.json").file_size <= 65536
                meta = package.read("manifest.json")
                manifest = json.loads(meta)
                assert manifest["identity"] == source_identity and manifest["seeds"] == seeds and manifest["files"] > 0
                (p / "manifest.json").write_bytes(meta)
                with package.open("outputs.tar.gz") as src, (p / "outputs.tar.gz").open("xb") as target:
                    shutil.copyfileobj(src, target)
            archive.unlink()
            restored = subprocess.check_output(["python3", "-B", ".github/actions/lean-report-compile-checkpoint/progress.py", "restore", p],
                                               env=os.environ | seeds | source_identity, text=True)
            assert re.search(r"LEAN_REPORT_PROGRESS restored=" + str(manifest["files"]) + r" bytes=[1-9][0-9]*", restored), restored
            print("ROW28_STAGE0_RESUMED", json.dumps({"stage":stage,"id":item["id"],"files":manifest["files"],"digest":item["digest"]}), flush=True)
