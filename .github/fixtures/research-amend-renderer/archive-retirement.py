"""Record the old archive's installation signals after the real amendment."""
from hashlib import sha256
from pathlib import Path
import json

def retirement(host, out):
    removed = [
        "Meta/tools-release.json",
        "tools/.release-sha256",
        "tools/StrataLint.Cli/StrataLint.Cli.csproj",
        "tools/scripts/agent/openproblem/op-land-amend.sh",
    ]
    signals = {name: (host/name).exists() for name in removed}
    cache = host/"build/tools-releases"
    cache_files = [str(p.relative_to(cache)) for p in cache.rglob("*") if p.is_file()]
    residual = {str(p.relative_to(host)): sha256(p.read_bytes()).hexdigest()
                for p in sorted((host/"tools").rglob("*")) if p.is_file()}
    proof = dict(bundle_paths=signals, cache_files=cache_files, remaining_files=residual)
    (out/"remaining-tools.json").write_text(json.dumps(proof, indent=2))
    assert not any(signals.values()) and set(cache_files) <= {"install.lock"}, proof
    return proof
