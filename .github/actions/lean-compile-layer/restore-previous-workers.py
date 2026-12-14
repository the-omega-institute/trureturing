"""Replay old checkpoints on a second checkout of the same unmodified worker source."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,subprocess,sys
from contextlib import contextmanager

@contextmanager
def sparse(db, copy, sha):
    def git(p,*args):
        return subprocess.check_output(['git','-C',p,*args]).decode().strip()
    git(db,'worktree','add','--detach','--no-checkout',copy,sha)
    try:
        prefixes=['.github/actions/lean-report-compile-checkpoint','Meta/tools-release.json']
        git(copy,'read-tree',sha)
        git(copy,'restore','--source='+sha,'--worktree','--',*prefixes)
        assert git(copy,'rev-parse','HEAD')==sha
        assert git(copy,'write-tree')==git(db,'rev-parse',sha+'^{tree}')
        yield copy
    finally:
        git(db,'worktree','remove','--force',copy)

def invoke(root, launcher):
    def git(p,*args):
        return subprocess.check_output(['git','-C',p,*args]).decode().strip()
    sha=git(root,'rev-parse','HEAD')
    with TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as name:
        copy=Path(name)/'source'
        with sparse(root,copy,sha):
            assert not (copy/'.lake').exists()
            (copy/'.lake').mkdir()
            assert (root/'Meta/tools-release.json').read_bytes()==(copy/'Meta/tools-release.json').read_bytes()
            assert (root/'tools/scripts/worktree/lean_actions_shards.py').is_file()
            (copy/'tools').mkdir()
            (copy/'tools/scripts').symlink_to((root/'tools/scripts').resolve(),target_is_directory=True)
            subprocess.run([sys.executable,'-B',launcher],cwd=copy,check=True)
        print('ROW28_ISOLATED_CHECKPOINTS',sha,flush=True)
if __name__=='__main__':
    with TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as staging:
        reader=Path(staging)/'restore-previous-workers.py'
        reader.write_text('"""Verify and install the interrupted workers\' checkpoints on the original compiler checkout."""\nfrom pathlib import Path\nimport hashlib\nimport json\nimport os\nimport re\nimport shutil\nimport subprocess\nimport tempfile\nimport zipfile\n\nhere = Path(__file__).resolve().parent\ncatalog = json.loads((here / "exclusive-inputs.json").read_bytes())\nstage = os.environ["STAGE"]\nrepo = os.environ["GITHUB_REPOSITORY"]\ngit = lambda *args: subprocess.check_output(["git", *args])\nsha = lambda data: hashlib.sha256(data).hexdigest()\ndef api(path):\n    return json.loads(subprocess.check_output(["gh", "api", f"repos/{repo}/{path}"]))\n\nassert stage in "0123" and len(stage) == 1\nassert (repo, git("rev-parse", "HEAD").decode().strip()) == (catalog["repository"], catalog["head"])\nassert os.environ["GITHUB_REF_NAME"] == catalog["consumer"] and os.environ["RUNNER_ARCH"] == "ARM64"\nassert os.environ["GITHUB_REF_PROTECTED"] == "true" and os.environ["RUNNER_OS"] == "Linux"\nassert not os.environ.get("LEAN_LAYER_TARGETS", "").strip()\nrows = catalog["workers"][stage]\nassert len(rows) == len({r["id"] for r in rows})\nsource_identity = {\n    "GITHUB_REF": "refs/heads/" + catalog["issuer"], "GITHUB_SHA": catalog["head"],\n    "GITHUB_RUN_ID": str(catalog["run"]), "GITHUB_REPOSITORY": repo,\n    "RUNNER_OS": "Linux", "RUNNER_ARCH": "ARM64"\n}\nseeds = {\n    "PROJECT_SEED": sha(json.dumps([catalog["head"], stage, []], separators=(",", ":")).encode()),\n    "DEPENDENCY_SEED": sha(git("ls-tree", "HEAD", "--", "lean-toolchain", "lake-manifest.json"))\n}\nwith tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as session:\n    for item in rows:\n        info = api(f"actions/artifacts/{item[\'id\']}")\n        owner = info["workflow_run"]\n        assert not info["expired"] and all(info[k] == item[k] for k in ("id", "name", "size_in_bytes", "digest"))\n        assert (owner["id"], owner["head_sha"], owner["head_branch"]) == (catalog["run"], catalog["head"], catalog["issuer"])\n        assert owner["repository_id"] == owner["head_repository_id"] == int(os.environ["GITHUB_REPOSITORY_ID"])\n        assert re.fullmatch(f"lean-compile-progress-{catalog[\'run\']}-{stage}-5-[1-9][0-9]*", item["name"])\n        with tempfile.TemporaryDirectory(dir=session) as scratch:\n            p = Path(scratch)\n            archive = p / "github.zip"\n            with archive.open("xb") as dest:\n                subprocess.run(["gh", "api", "--allow-escape-sequences", f"repos/{repo}/actions/artifacts/{item[\'id\']}/zip"], stdout=dest, check=True)\n            with archive.open("rb") as src:\n                assert "sha256:" + hashlib.file_digest(src, "sha256").hexdigest() == item["digest"]\n            assert archive.stat().st_size == item["size_in_bytes"]\n            with zipfile.ZipFile(archive) as package:\n                assert sorted(package.namelist()) == ["manifest.json", "outputs.tar.gz"] and package.getinfo("manifest.json").file_size <= 65536\n                meta = package.read("manifest.json")\n                manifest = json.loads(meta)\n                assert manifest["identity"] == source_identity and manifest["seeds"] == seeds and manifest["files"] > 0\n                (p / "manifest.json").write_bytes(meta)\n                with package.open("outputs.tar.gz") as src, (p / "outputs.tar.gz").open("xb") as target:\n                    shutil.copyfileobj(src, target)\n            archive.unlink()\n            restored = subprocess.check_output(["python3", "-B", ".github/actions/lean-report-compile-checkpoint/progress.py", "restore", p],\n                                               env=os.environ | seeds | source_identity, text=True)\n            assert re.search(r"LEAN_REPORT_PROGRESS restored=" + str(manifest["files"]) + r" bytes=[1-9][0-9]*", restored), restored\n            print("LEAN_EXCLUSIVE_RECOVERY", json.dumps({"stage":stage,"id":item["id"],"files":manifest["files"],"digest":item["digest"]}), flush=True)\n')
        source=Path(__file__).resolve().with_name('exclusive-inputs.json')
        (reader.parent/source.name).write_bytes(source.read_bytes())
        invoke(Path.cwd(),reader)
