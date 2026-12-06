"""Check fresh seed products independently of the producer."""
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import zipfile

area, checkout, accepted, executable = map(Path, sys.argv[1:5])
scope = int(sys.argv[5])
expected = next(row for row in json.loads(accepted.read_bytes())["rows"] if row["scope"] == scope)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def signature(document):
    return hashlib.sha256(json.dumps(document, ensure_ascii=False, sort_keys=True).encode()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


identity = read(area / "comparison.json")
assert identity["historical_head"] == expected["head"]
assert "Meta/tools-release.json" not in identity["candidate_files_sha256"]
assert not (checkout / "Meta/tools-release.json").exists()
for name in ("targets", "roots", "documents", "changed"):
    assert digest(area / name) == expected["outputs"][name], name
assert read(area / "plan.json")["targets"] == expected["targets"]

reference = read(area / "reference.json")
selection = read(area / "reference/logs/selected-modules.json")
work = read(area / "reference/logs/work.json")
assert reference["names"] == sorted(row["module"] for row in selection["modules"])
assert len(reference["names"]) == len(set(reference["names"])) == scope
assert sorted(work["extracted_module_names"]) == reference["names"]
assert work["compiled_modules"] == 0 and work["compiled_module_names"] == []

compiled = read(area / "compiled.json")
assert compiled and all(digest(checkout / name) == value for name, value in compiled.items())
for row in selection["dependencies"]:
    base = "/" + row["module"].replace(".", "/") + ".olean"
    assert any(path.endswith(base) for path in compiled), row["module"]

report = area / "reference/scoped-lean-report.json"
assert set(reference["outputs"]) == {"", ".sha256", ".input.attestation", ".provenance.json", ".materials.zip"}
assert all(digest(Path(str(report) + suffix)) == value for suffix, value in reference["outputs"].items())
provenance = read(Path(str(report) + ".provenance.json"))
origins = provenance["module_origins"]
assert sorted(origins) == reference["names"]
production = reference["production_origin"]
live = checkout / ".lake/build/lean-inspector/producer/bin/reportInspector"
assert digest(live) == production["inspector_executable_sha256"]
assert all(all(row[field] == value for field, value in production.items()) for row in origins.values())
assert signature({name: {k: v for k, v in row.items() if k not in production}
                  for name, row in origins.items()}) == reference["semantic_origins_sha256"]
assert signature(provenance["inputs"]) == reference["source_inputs_sha256"]
typed = sorted(name for name, row in origins.items() if row["input_projection"]["inputs"])
plain = sorted(origins.keys() - set(typed))
assert reference["omitted"] == sorted([typed[0], *plain[:18 if scope == 373 else 10]])

full, partial = area / "remote", area / "partial"
anchors = [(area / f"{name}.sha256").read_text() for name in ("remote", "partial")]
assert json.loads(subprocess.check_output([executable, "audit-pair", str(scope), full, partial, *anchors])) == reference["omitted"]
measurements = {}
for directory in (full, partial):
    index = read(directory / "index.json")
    descriptor = index["shards"]["scope"]
    with tarfile.open(directory / "report.tar.gz", "r|gz") as archive:
        first = archive.next()
        assert first.name == "shard-members.json" and first.isfile()
        manifest = json.load(archive.extractfile(first))
        assert list(manifest) == descriptor["members"] == sorted(index["targets"])
        paths = {path for row in manifest.values() for path in row["paths"]}
        while entry := archive.next():
            assert entry.isfile() and entry.name in paths
            paths.remove(entry.name)
            with archive.extractfile(entry) as stream:
                content = stream.read()
            assert digest(area / "local" / Path(entry.name).name) == hashlib.sha256(content).hexdigest()
            if entry.name.endswith(".zip"):
                with zipfile.ZipFile(io.BytesIO(content)) as module:
                    origin = json.loads(module.read("raw-lean-report.json.provenance.json"))
                    assert origin == origins[origin["module"]]
        assert not paths
    measurements[directory.name] = {"archive_sha256": descriptor["sha256"], "bytes": descriptor["bytes"],
                                    "targets": len(descriptor["members"])}
print(json.dumps({
    "scope": scope, "compiled_files": len(compiled), "typed_modules": len(typed),
    "compiled_sha256": signature(compiled), "anchors": anchors, "archives": measurements,
    "reference": reference, "comparison": identity,
}, indent=2, sort_keys=True))
