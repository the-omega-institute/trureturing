"""Exercise the documented selftest on the actual aggregate-free Git revision."""
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile
import tomllib

PROFILE = "Meta/admission-selftest/mise.toml"
SELECTION = "Meta/admission-selftest/source.json"
PREVIOUS = "Meta/current-admission/mise.toml"
SPEC = "docs/develop/spec/golden-ledger-repo-spec.md"
FILEMAP = "Meta/FILEMAP.toml"
DOMAINS = "Meta/domains.yaml"
TOOL = "http:trureturing-admission"
ABSENT = ("tools", "build/tools-releases", "Meta/tools-release.json")
ARCHES = {("Darwin", "arm64"): "macos-26", ("Linux", "aarch64"): "ubuntu-24.04-arm"}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical_inputs(root_bytes, read):
    names = tomllib.loads(root_bytes.decode()).get("include", [])
    assert len(set(names)) == len(names)
    assert all(re.fullmatch(r"FILEMAP(?:\.[a-z0-9]+)+\.toml", n) for n in names)
    return {FILEMAP:root_bytes, DOMAINS:read(DOMAINS)} | {"Meta/"+n:read("Meta/"+n) for n in names}


def transcript(data):
    marker = b"SELFTEST PASS\n"
    assert data.count(marker) == 1
    text = data[data.index(marker):]
    lines = text.splitlines(keepends=True)
    assert len(lines) == 6 and lines[0] == marker
    for line, label in zip(lines[1:3], (b"CANONICAL_FILEMAP", b"CANONICAL_DOMAINS")):
        assert re.fullmatch(label + rb" [0-9a-f]{64}\n", line)
    assert lines[3] == b"GOVERNANCE tower=pass banned-api=pass banned-symbols=pass tools-namespace=pass\n"
    assert lines[4].startswith(b"RULES SL-") and lines[5].startswith(b"DEFERRED ")
    return text


def expected(reference, runner):
    old = transcript(reference["platforms"][runner]["legacy"].encode()).splitlines(keepends=True)
    oracle = transcript(reference["oracle"]["output"].encode()).splitlines(keepends=True)
    assert old[:1] + old[3:] == oracle[:1] + oracle[3:]
    return b"".join(old[:1] + oracle[1:3] + old[3:])


@contextmanager
def changed(path, replacement):
    before = path.read_bytes()
    assert before != replacement
    try:
        path.write_bytes(replacement)
        yield
    finally:
        path.write_bytes(before)


def qualify_checkout(root, output, reference):
    root, output = Path(root).resolve(), Path(output).resolve()
    output.mkdir(exist_ok=True, parents=True)
    read = lambda name:(root/name).read_bytes()
    def absent():
        assert all(not os.path.lexists(root/name) for name in ABSENT)
        assert not subprocess.check_output(["git", "-C", root, "ls-tree", "HEAD", "--", "tools", "Meta/tools-release.json"])
    absent()
    revision = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"],text=True).strip()
    assert revision == reference["retired"]
    system, arch = platform.system(), platform.machine()
    runner = ARCHES[(system,arch)]
    protected = {name:sha(read(name)) for name in reference["inputs"]}
    assert protected == reference["inputs"]
    assert {k:sha(b) for k,b in canonical_inputs(read(FILEMAP),read).items()} == reference["oracle"]["inputs"]
    selection = json.loads(read(SELECTION))
    assert selection == reference["selection"] and b"`make selftest`" in read(SPEC)
    records = {}
    env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS":str(root), "MISE_YES":"1", "DOTNET_NOLOGO":"1",
                        "DOTNET_CLI_TELEMETRY_OPTOUT":"1", "MAKEFLAGS":"--no-print-directory"}

    def run(case):
        absent()
        proc = subprocess.run(["make","selftest"],cwd=root,env=env,capture_output=True,timeout=900)
        for stream in ("stdout","stderr"):
            (output/(case+"."+stream)).write_bytes(getattr(proc,stream))
        records[case] = {"argv":["make","selftest"], "exit":proc.returncode, "stdout":sha(proc.stdout), "stderr":sha(proc.stderr)}
        return proc

    def mise(*args):
        return subprocess.check_output(["mise","--quiet","-C","Meta/admission-selftest",*args],cwd=root,env=env,text=True).strip()

    with tempfile.TemporaryDirectory(prefix="admission-selftest-") as scratch:
        # Keep withdrawal isolated from other parallel host checks and their mise stores.
        for setting in ("MISE_DATA_DIR", "MISE_CACHE_DIR", "MISE_STATE_DIR"):
            env[setting] = str(Path(scratch)/setting.lower())
        mise("install",TOOL)
        installed = Path(mise("where",TOOL))
        inventory = installed/"selftest-sources"/selection["source"]/"inventory.json"
        assert sha(inventory.read_bytes()) == selection["inventory_sha256"]
        executable = sha((installed/"trureturing-admission").read_bytes())
        assert executable == reference["platforms"][runner]["binary"]
        run("selected")
        versions = "Directory.Packages.props"
        source = read(versions)
        expression = rb'(<PackageVersion\s+Include="Microsoft\.CodeAnalysis\.BannedApiAnalyzers"\s+Version=")([^"]+)(")'
        mutated, count = re.subn(expression, lambda match: match[1]+b"0.0.0-test"+match[3],source)
        assert count == 1
        with changed(root/versions,mutated):
            run("wrong-analyzer")
        projects = "Meta/engineering-projects.json"
        registered = json.loads(read(projects))
        target, = [row for row in registered["projects"] if row["path"]=="tools/StrataLint.Cli/StrataLint.Cli.csproj"]
        assert target["root_namespace"] == "StrataLint.Cli"
        target["root_namespace"] = "Changed.Cli"
        with changed(root/projects,json.dumps(registered).encode()):
            run("wrong-namespace")
        raw = read(DOMAINS)
        carrier = b"  Carrier:\n    stratum: S0"
        assert raw.count(carrier)==1
        with changed(root/DOMAINS, raw.replace(carrier,carrier.replace(b"S0",b"S1"))):
            run("wrong-route")
        with changed(root/SELECTION, json.dumps(selection|{"inventory_sha256":"0"*64}).encode()):
            run("wrong-inventory")
        parked = Path(scratch)/"withdrawn-inventory"
        inventory.parent.rename(parked)
        try: run("withdrawn")
        finally: parked.rename(inventory.parent)
        with changed(root/PROFILE,read(PREVIOUS)):
            mise("install",TOOL)
            run("rollback")
        run("restored")
    absent()
    assert {name:sha(read(name)) for name in protected} == protected
    payload = dict(revision=revision, system=system, arch=arch, inputs=protected, selection=selection,
                   binary=executable, historical=reference["platforms"][runner]["artifact_digest"],
                   records=records, withdrawn=list(ABSENT))
    (output/"selftest-verified.json").write_text(json.dumps(payload,indent=2)+"\n")
    verify_evidence(payload,output,reference)
    return payload


def verify_evidence(payload, dest, reference):
    dest = Path(dest)
    assert json.loads((dest/"selftest-verified.json").read_bytes()) == payload
    runner = ARCHES[(payload["system"],payload["arch"])]
    assert payload["revision"] == reference["retired"] and payload["inputs"] == reference["inputs"]
    assert payload["selection"] == reference["selection"] and payload["withdrawn"] == list(ABSENT)
    proof = reference["platforms"][runner]
    assert payload["binary"] == proof["binary"] and payload["historical"] == proof["artifact_digest"]
    cases = {"selected","restored","wrong-route","wrong-inventory","wrong-analyzer","wrong-namespace","withdrawn","rollback"}
    assert set(payload["records"]) == cases
    errors = {"wrong-analyzer":b"expected 0.0.0-test", "wrong-namespace":b"does not match Changed.Cli",
              "wrong-route":b"SELFTEST FAIL invariant mismatch", "wrong-inventory":b"inventory differs from the host pin",
              "withdrawn":b"SELFTEST FAIL", "rollback":b"USAGE"}
    for case, rec in payload["records"].items():
        assert rec["argv"] == ["make","selftest"]
        out,err = ((dest/(case+"."+s)).read_bytes() for s in ("stdout","stderr"))
        assert sha(out) == rec["stdout"] and sha(err) == rec["stderr"]
        if case in errors:
            assert rec["exit"] == 2 and b"SELFTEST PASS" not in out and errors[case] in err,(case,out,err)
        else:
            assert rec["exit"] == 0 and not err and out == expected(reference,runner),(case,out,err)
    assert (dest/"selected.stdout").read_bytes() == (dest/"restored.stdout").read_bytes()
