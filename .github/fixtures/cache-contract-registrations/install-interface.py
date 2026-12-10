"""Install the adopted Reg interface on this historical consumer and verify each source."""
from hashlib import sha256
from pathlib import Path
import json
import os
import subprocess

def bind_interface(host, control, out):
    binding = json.loads((control / "interface-binding.json").read_bytes())
    config = host / ".config/mise/conf.d/reg-interface.toml"
    config.parent.mkdir(parents=True, exist_ok=True)
    config.write_bytes((control / "reg-interface.toml").read_bytes())
    assert sha256(config.read_bytes()).hexdigest() == binding["profile"]
    deps = host / "Reg/lake-manifest.json"
    manifest = json.loads(deps.read_bytes())
    old, = [item for item in manifest["packages"] if item["name"] == "leanInspectorInterface"]
    assert old["type"] == "path" and old["dir"] == "../tools/lean-inspector-interface"
    manifest["packages"][manifest["packages"].index(old)] = binding["package"]
    deps.write_text(json.dumps(manifest, indent=1) + "\n")
    (host / "Reg/lakefile.toml").write_bytes((control / "adopted-reg-lakefile.toml").read_bytes())
    checkout = host / ".lake/packages/leanInspectorInterface"
    assert subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip() == binding["package"]["rev"]
    env = os.environ | {"MISE_OVERRIDE_CONFIG_FILENAMES": config.name, "MISE_CEILING_PATHS": str(config.parent.parent),
                        "MISE_TRUSTED_CONFIG_PATHS": str(config.parent)}
    mise = ["mise", "-q", "-C", str(config.parent)]
    subprocess.run(mise + ["install", "http:trureturing-interface-inventory"], env=env, check=True)
    exe = subprocess.check_output(mise + ["which", "trureturing-interface-inventory", "--tool", "http:trureturing-interface-inventory"], env=env, text=True).strip()
    assert Path(exe).is_absolute() and Path(exe).is_file()
    # Use the same toolchain as the original producer shard for the live Lake query.
    subprocess.run(["bash", "tools/scripts/workflow/install-lean-toolchain.sh", "lean-toolchain"], cwd=host, check=True)
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"]
    packet = json.loads(subprocess.check_output([exe, "--ledger-sources", str(host)], cwd=host))
    observed = {entry["path"]: sha256(bytes(entry["bytes"])).hexdigest() for entry in packet}
    assert len(observed) == len(packet) == 5 and observed == binding["sources"], observed
    for filename, digest in observed.items():
        assert sha256((host / filename).read_bytes()).hexdigest() == digest
    os.environ["TRURETURING_FROZEN_INTERFACE_INVENTORY"] = exe
    (out / "interface.json").write_text(json.dumps(dict(profile=binding["profile"], revision=binding["package"]["rev"],
                                                     assets=binding["assets"], sources=observed), indent=2))
