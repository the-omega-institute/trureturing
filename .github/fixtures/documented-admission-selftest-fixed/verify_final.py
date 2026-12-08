"""Exercise the host's documented selftest and verify raw transcripts from hosted ARM runners."""
from contextlib import contextmanager
from pathlib import Path
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import tomllib

PROFILE = "Meta/admission-selftest/mise.toml"
SELECTION = "Meta/admission-selftest/source.json"
PREVIOUS = "Meta/current-admission/mise.toml"
SPEC = "docs/develop/spec/golden-ledger-repo-spec.md"
REGISTRY = "Meta/FILEMAP.toml"
INPUTS = [PROFILE, SELECTION, PREVIOUS, SPEC, REGISTRY, "Makefile", "Meta/engineering-projects.json", "Directory.Packages.props", "Meta/domains.yaml"]
CMD = ["make", "selftest"]
TOOL = "http:trureturing-admission"
MUTATIONS = {
    "tower": "TOWER: csharp-architecture verification must be verified",
    "namespace": "namespace Changed.Tests does not match StrataLint.Engine.Tests",
    "carrier": "invariant mismatch",
}
def sha(raw):return hashlib.sha256(raw).hexdigest()
def digest(path):return sha(path.read_bytes())

@contextmanager
def change(path,raw):
    original=path.read_bytes()
    assert raw!=original
    try:
        path.write_bytes(raw)
        yield
    finally:path.write_bytes(original)

def qualify_host(host,output):
    host=host.resolve()
    output.mkdir(exist_ok=True)
    system,arch=platform.system(),platform.machine()
    # Every test writes in the disposable runner checkout or job temp.
    assert os.getenv("RUNNER_ENVIRONMENT")=="github-hosted" and (system,arch) in (("Linux","aarch64"),("Darwin","arm64"))
    env=os.environ|{"MISE_TRUSTED_CONFIG_PATHS":str(host),"MISE_YES":"1","DOTNET_NOLOGO":"1","DOTNET_CLI_TELEMETRY_OPTOUT":"1","DOTNET_CLI_USE_MSBUILD_SERVER":"0","MSBUILDDISABLENODEREUSE":"1","MAKEFLAGS":"--no-print-directory"}
    def call(*argv):
        return subprocess.check_output(argv,cwd=host,env=env).decode().strip()
    def record(label,argv=CMD):
        p=subprocess.run(argv,cwd=host,env=env,capture_output=True,timeout=900)
        (output/(label+".stdout")).write_bytes(p.stdout)
        (output/(label+".stderr")).write_bytes(p.stderr)
        return dict(argv=argv,exit=p.returncode,stdout=sha(p.stdout),stderr=sha(p.stderr))
    def run(label,argv=CMD):
        records[label]=record(label,argv)
        print(label,records[label]["exit"],flush=True)
        return records[label]
    def assert_pass(label):
        assert records[label]["exit"]==0 and b"SELFTEST PASS\n" in (output/(label+".stdout")).read_bytes(),label
    original={name:digest(host/name) for name in INPUTS}
    assert "\x60make selftest\x60" in (host/SPEC).read_text()
    candidate=call("git","rev-parse","HEAD")
    tracked=call("git","ls-files","--","tools")
    assert not tracked and not (host/"tools").exists() and not (host/"build/tools-releases").exists()
    selection=json.loads((host/SELECTION).read_bytes())
    pin=json.loads((host/"Meta/tools-release.json").read_bytes())
    records={}
    # Install the host's own original archive and cache using its public installer.
    call("python3",".github/scripts/install-tools.py","--archive-only")
    cache=host/"build/tools-releases"
    archive=cache/(pin["sha256"]+".tar.gz")
    assert digest(archive)==pin["sha256"]
    tools=host/"tools"
    assert tools.is_dir()
    run("legacy",["make","-C","tools","selftest"])
    assert_pass("legacy")
    call("mise","--quiet","-C","Meta/admission-selftest","install",TOOL)
    installation=Path(call("mise","-C","Meta/admission-selftest","where",TOOL))
    inv=installation/"selftest-sources"/selection["source"]/"inventory.json"
    assert digest(inv)==selection["inventory_sha256"]
    run("installed");assert_pass("installed")
    controls={}
    for label,relative,old,new in (
        ("tower","tools/TOWER.yaml",b"verification: verified",b"verification: unverified"),
        ("namespace","tools/tests/StrataLint.Engine.Tests/Architecture/Capabilities/CapabilityConstructionTests.cs",b"namespace StrataLint.Engine.Tests;",b"namespace Changed.Tests;"),
        ("carrier","Meta/domains.yaml",b"  Carrier:\n    stratum: S0",b"  Carrier:\n    stratum: S1"),
    ):
        path=host/relative
        raw=path.read_bytes()
        if label=="tower":
            first=raw.index(b"  - id: csharp-architecture\n")
            pos=raw.index(old,first)
        else:
            assert raw.count(old)==1
            pos=raw.index(old)
        mutated=raw[:pos]+new+raw[pos+len(old):]
        controls[label]=(relative,raw,mutated)
        with change(path,mutated):
            run("legacy-"+label,["make","-C","tools","selftest"])
    # Remove the whole legacy installation, the whole cache and its active pin.
    parked=output.parent/(output.name+"-withdrawn")
    parked.mkdir()
    tools.rename(parked/"tools")
    cache.rename(parked/"archive-cache")
    (host/"Meta/tools-release.json").rename(parked/"tools-release.json")
    absent=lambda: all(not p.exists() for p in (tools,cache,host/"Meta/tools-release.json"))
    assert absent()
    run("cold");assert_pass("cold")
    for label,(relative,raw,mutated) in controls.items():
        path=host/relative
        if label=="carrier":
            with change(path,mutated):run("cold-"+label)
        else:
            path.parent.mkdir(parents=True,exist_ok=True)
            try:
                path.write_bytes(mutated)
                call("git","add","-f","--",relative)
                run("cold-"+label)
            finally:
                call("git","reset","--quiet","HEAD","--",relative)
                # Only the two newly materialized temporary tracked inputs exist here.
                shutil.rmtree(tools)
        assert absent()
    with change(host/SELECTION,json.dumps(selection|{"inventory_sha256":"0"*64}).encode()):
        run("invalid-selection")
    # Rolling back the independently selected runtime provides the immediately preceding host program.
    previous=(host/PREVIOUS).read_bytes()
    with change(host/PROFILE,previous):
        call("mise","--quiet","-C","Meta/admission-selftest","install",TOOL)
        run("rollback")
    old_version=tomllib.loads(previous.decode())["tools"][TOOL]["version"]
    new_version=tomllib.loads((host/PROFILE).read_text())["tools"][TOOL]["version"]
    assert old_version!=new_version
    holding=parked/"governance-material"
    inv.parent.rename(holding)
    try:run("missing-inventory")
    finally:holding.rename(inv.parent)
    run("restored");assert_pass("restored")
    assert absent() and {name:digest(host/name) for name in INPUTS}==original
    payload=dict(revision=candidate,system=system,arch=arch,inputs=original,selection=selection,
        archive=pin["sha256"],historical_source=pin["source_sha"],old_version=old_version,new_version=new_version,
        withdrawn=["tools","build/tools-releases","Meta/tools-release.json"],records=records)
    verify_evidence(payload,output)
    return payload

def verify_evidence(payload,dest):
    records=payload["records"]
    assert set(records)=={"legacy","installed","cold","restored","rollback","invalid-selection","missing-inventory"}|{"legacy-"+label for label in MUTATIONS}|{"cold-"+label for label in MUTATIONS}
    def raw(label,key):
        data=(dest/(label+"."+key)).read_bytes()
        assert sha(data)==records[label][key]
        return data
    def transcript(label):
        out=raw(label,"stdout")
        start=out.index(b"SELFTEST PASS\n")
        lines=out[start:].splitlines()
        assert len(lines)==6 and lines[0]==b"SELFTEST PASS"
        assert re.fullmatch(rb"CANONICAL_FILEMAP [0-9a-f]{64}",lines[1]) and re.fullmatch(rb"CANONICAL_DOMAINS [0-9a-f]{64}",lines[2])
        assert lines[3]==b"GOVERNANCE tower=pass banned-api=pass banned-symbols=pass tools-namespace=pass"
        assert lines[4].startswith(b"RULES SL-") and lines[5].startswith(b"DEFERRED SL-")
        return out[start:]
    for label,record in records.items():
        assert record["argv"]==(["make","-C","tools","selftest"] if label.startswith("legacy") else CMD)
        err=raw(label,"stderr")
        if label in ("legacy","installed","cold","restored"):
            assert record["exit"]==0 and not b"SELFTEST FAIL" in err
            assert transcript(label)==transcript("legacy")
        else:
            assert record["exit"]!=0 and b"SELFTEST PASS" not in raw(label,"stdout"),label
            if label=="rollback":assert b"USAGE" in err
            elif label=="invalid-selection":assert b"inventory differs from the host pin" in err
            elif label=="missing-inventory":assert b"SELFTEST FAIL" in err
            else:
                mutation=label.split("-",1)[1]
                assert MUTATIONS[mutation].encode() in err,(label,err)
    assert payload["withdrawn"]==["tools","build/tools-releases","Meta/tools-release.json"]
    assert set(payload["inputs"])==set(INPUTS) and payload["old_version"]!=payload["new_version"]
