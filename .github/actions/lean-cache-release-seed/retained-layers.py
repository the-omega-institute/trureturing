"""Check the producing jobs and immutable Actions artifacts before downloading any layer."""
import hashlib
from pathlib import Path
import sys
import json
import os
import subprocess

CATALOG = [{'stage': 'common', 'id': 16137977168, 'digest': 'sha256:c3eb964f53fb02b4b968552442f028fe3795f0bb9636ea39985cb47a6e54d484', 'size': 3773211025, 'job': 147223541484, 'job_name': 'parallel-compile / Select Release seeds and compile shared imports'}, {'stage': '0', 'id': 16217660248, 'digest': 'sha256:d5fada8f9b8418136f52e0d3e6e907025fc87ab8daae32011c120aaa33642ae6', 'size': 7538339249, 'job': 147741451736, 'job_name': 'parallel-compile / Compile exclusive Lean modules (0)'}, {'stage': '1', 'id': 16184205933, 'digest': 'sha256:d1009f89b2ff236ea945eaa01c03b77d9683bcab7fd0e0ab713b14bf1a47dadb', 'size': 4972320474, 'job': 147414452124, 'job_name': 'parallel-compile / Compile exclusive Lean modules (1)'}, {'stage': '2', 'id': 16160416215, 'digest': 'sha256:548537ab7373ab61e3cad8c9f0b70cf15f0e9be356dc198d2f6a4da7512ffee6', 'size': 2436408219, 'job': 147228865460, 'job_name': 'parallel-compile / Compile exclusive Lean modules (2)'}, {'stage': '3', 'id': 16144660748, 'digest': 'sha256:ad06b342db583331c54828098425426e3a5fa071f91e17b87ce5111fbacbdf68', 'size': 3397610763, 'job': 147228865507, 'job_name': 'parallel-compile / Compile exclusive Lean modules (3)'}]
SOURCE = '5daf2a6c36bb23f7e412067be63ee13aacc2bad6'
RUN = 47991180393
REPO = "the-omega-institute/trureturing"
BRANCH = "integration-ci-omega-quiet-checkpoint-handoff-c03eb8b0b5cf-tests"

def api(path):
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{REPO}/{path}"]))

def verify():
    assert os.environ["GITHUB_REPOSITORY"] == REPO and os.environ["GITHUB_REF_NAME"] == BRANCH
    assert os.environ["GITHUB_REF_PROTECTED"] == "true"
    original = api(f"actions/runs/{RUN}/attempts/4")
    assert (original["id"],original["head_sha"],original["head_branch"],original["run_attempt"],
            original["conclusion"],original["event"],original["path"]) == (
            RUN,SOURCE,BRANCH,4,"failure","workflow_dispatch",".github/workflows/ci-publication-verify.yml")
    for layer in CATALOG:
        artifact = api(f"actions/artifacts/{layer['id']}")
        job = api(f"actions/jobs/{layer['job']}")
        assert job["status"] == "completed" and job["conclusion"] == "success"
        assert (job["run_id"],job["head_sha"],job["name"]) == (RUN,SOURCE,layer["job_name"])
        assert (artifact["id"],artifact["name"],artifact["digest"],artifact["size_in_bytes"],artifact["expired"]) == (
            layer["id"],f"lean-compile-{RUN}-{layer['stage']}",layer["digest"],layer["size"],False)
        issuer = artifact["workflow_run"]
        assert issuer["id"] == RUN and issuer["head_sha"] == SOURCE and issuer["head_branch"] == BRANCH
        assert issuer["repository_id"] == issuer["head_repository_id"] == 1296799024
        print("HANDOFF_LAYER_SELECTED", json.dumps(layer,sort_keys=True), flush=True)

def restore(stage):
    root = Path.cwd()
    sys.path.insert(0,str(root/'tools/scripts/worktree'))
    import lean_compile_layers as native

    checked_out = native.checkout(root)
    assert checked_out == os.environ['GITHUB_SHA']
    # The publication job has compared the complete trees and registered controller inputs.
    # Read the manifest with its producer identity. Derive every other field from this checkout.
    identity_file = Path(os.environ['RUNNER_TEMP'])/'retained-compiler-source.json'
    identity = json.loads(identity_file.read_bytes())
    assert identity == {'source': SOURCE,'candidate': checked_out}
    row, = [r for r in CATALOG if r['stage']==stage]
    artifact = Path(os.environ['RUNNER_TEMP'])/'lean-compile'/(stage+'.tar.gz')
    with native.tools_install_guard(root):
        modules=native.workspace_modules(root)
        targets=native.release_roots(modules)
        layers=native.partition(native.scoped_imports(root,modules,targets),targets)
        scope=[(key,sorted(part.owned)) for key,part in layers.items()]
        manifest_identity={'schema':1,'source':SOURCE,'config':native.lake_configuration(root),
                           'platform':list(native.binary_platform()),'stage':stage,
                           'partition':hashlib.sha256(json.dumps(scope).encode()).hexdigest()}
        owned={name: modules[name] for name in layers[stage].owned}
        with native.cache_guard(root):
            native.recover(root,owned,artifact,manifest_identity)
    artifact.unlink()
    print('HANDOFF_LAYER_RECOVERED',stage,row['id'],row['digest'],SOURCE,flush=True)

if __name__=='__main__':
    if sys.argv[1:]==['catalog']:
        verify()
    else:
        stage,=sys.argv[1:]
        restore(stage)
