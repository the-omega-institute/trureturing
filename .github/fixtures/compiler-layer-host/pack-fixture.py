"""Package the fixture's Lake outputs with the aggregate's own layer writer."""
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path.cwd() / "tools/scripts/worktree"))
from lean_compile_layers import (
    STAGES, binary_platform, cache_guard, checkout, lake_configuration, pack,
    partition, release_roots, scoped_imports, workspace_modules,
)

root = Path.cwd()
destination = Path(sys.argv[1])
with cache_guard(root):
    source = checkout(root)
    modules = workspace_modules(root)
    targets = release_roots(modules)
    layers = partition(scoped_imports(root, modules, targets), targets)
    scope = [(key, sorted(part.owned)) for key, part in layers.items()]
    partition_sha = hashlib.sha256(json.dumps(scope).encode()).hexdigest()
    for stage in STAGES:
        layer = layers[stage]
        identity = dict(schema=1, source=source, config=lake_configuration(root),
                        platform=list(binary_platform()), stage=stage, partition=partition_sha)
        pack(root, {name: modules[name] for name in layer.owned}, destination / (stage + ".tar.gz"), identity)
        print(f"LEAN_COMPILE_LAYER packed stage={stage} source={source} roots={len(layer.roots)}")
