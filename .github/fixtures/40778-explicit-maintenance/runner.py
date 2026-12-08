"""Replay the original Make entries and the component candidate on hosted service platforms."""
import hashlib
import json
import os
import platform
import subprocess
import sys
import tempfile
from pathlib import Path

import compare_providers as fixture


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    scratch = Path(os.environ["RUNNER_TEMP"])
    host = Path("consumer").resolve()
    component = Path("component").resolve()
    origin = json.loads((fixture.AREA / "inventory/originals.json").read_bytes())
    inputs = json.loads((fixture.AREA / "draft.json").read_bytes())
    for checkout, revision in ((host, origin["ordinary_source"]), (component, inputs["head"])):
        assert subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip() == revision
    result = scratch / "explicit-maintenance-evidence"
    result.mkdir()
    archive = scratch / "trureturing-tools.tar.gz"
    subprocess.run(["gh", "release", "download", origin["pin"]["version"], "-R",
                    "the-omega-institute/trureturing-tools", "--pattern", archive.name, "--dir", scratch], check=True)
    assert digest(archive) == origin["pin"]["sha256"]
    # Use the host's own pins for the old CLI and distribution resolver.
    config = host / ".config/mise/conf.d"
    for filename in ("distribution.toml", "reg-workspace.toml", "reg-interface.toml", "chrono-pr.toml"):
        subprocess.run(["mise", "-C", config, "install"], env={**os.environ,
                       "MISE_TRUSTED_CONFIG_PATHS": str(host), "MISE_CEILING_PATHS": str(config.parent),
                       "MISE_OVERRIDE_CONFIG_FILENAMES": filename}, check=True)
    subprocess.run(["mise","-C",host/"Meta/worktree-run","install","http:chrono-worktree"], check=True,
                   env={**os.environ, "MISE_TRUSTED_CONFIG_PATHS":str(host),"MISE_CEILING_PATHS":str(host/"Meta")})
    public_pin = None
    if inputs.get("release"):
        public_pin = (fixture.AREA/"released-worker.toml").read_text()
        import tomllib
        spec = tomllib.loads(public_pin)['tools']['http:chrono-worktree']
        assert 'v'+spec['version'] == inputs['release']['tag']
        worker_profile = scratch/'worker-profile'
        worker_profile.mkdir()
        (worker_profile/'mise.toml').write_text(public_pin)
        env = dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(worker_profile),MISE_CEILING_PATHS=str(scratch))
        subprocess.run(["mise","-C",worker_profile,"install","http:chrono-worktree"],check=True,env=env)
        binary = Path(subprocess.check_output(["mise","-C",worker_profile,"which","chrono-worktree","--tool","http:chrono-worktree"],text=True,env=env).strip())
        platform_id = 'macos-arm64' if sys.platform=='darwin' else 'linux-x64'
        assert spec['platforms'][platform_id]['checksum']=='sha256:'+digest(binary)
    else:
        target = scratch/"worker-target"
        env = {**os.environ, "CARGO_TARGET_DIR": str(target)}
        subprocess.run(["cargo","+stable","build","--release","--locked","--manifest-path",
                        component/"crates/worktree/Cargo.toml"], env=env, check=True)
        binary = target/"release/chrono-worktree"
    fixture.BIN = binary
    fixture.STORE = host
    fixture.PACKAGE = archive
    summaries = {}
    for mode in ("archive", "guarded", "transition"):
        output = result/mode
        output.mkdir()
        with tempfile.TemporaryDirectory(dir=scratch) as name:
            fixture.exercise(Path(name).resolve(), mode, output, public_pin)
        data = json.loads((output/"verified.json").read_bytes())
        summaries[mode] = {k: {n: obs.get(n) for n in ("status","requests_consumed")} for k,obs in data["reports"].items()}
    assert summaries["archive"]["installed-run"] == summaries["transition"]["installed-run"]
    assert summaries["transition"]["installed-run"]["requests_consumed"] == 3
    assert summaries["transition"]["refusal"]["requests_consumed"] == 0
    assert summaries["transition"]["restored"]["requests_consumed"] == 1
    actual={}
    if 'host_selection' in inputs:
        selected=inputs['host_selection']
        actual_host=Path('adoption').resolve()
        for case,rev in (('candidate',selected['head']),('retired',selected['retired'])):
            output=result/case
            output.mkdir()
            with tempfile.TemporaryDirectory(dir=scratch) as name:
                fixture.exercise(Path(name).resolve(),'transition',output,public_pin,
                                 dict(database=actual_host,revision=rev,aggregate=case=='candidate'))
            observation=json.loads((output/'verified.json').read_bytes())['fixture_build']
            assert observation['revision']==rev and observation['makefile']==selected['makefile_sha256']
            withdrawn=observation['pin_transition']
            assert withdrawn['current']==rev and withdrawn['restored_tree']==observation['tree']
            assert {a:r['exit'] for a,r in withdrawn['rollback_results'].items()}=={'install':2,'run':2}
            actual[case]=dict(revision=rev,tree=observation['tree'],makefile=observation['makefile'],
                              withdrawn=withdrawn['rollback'],restored=withdrawn['restored'],worker=observation['worktree'])
    (result/"summary.json").write_text(json.dumps(dict(host=origin["ordinary_source"],component=inputs["head"],
            system=platform.system(),machine=platform.machine(),worker_sha256=digest(binary),release=inputs.get("release"),
            old_archive=digest(archive),actual=actual,results=summaries),indent=2)+"\n")

if __name__ == "__main__":
    main()
