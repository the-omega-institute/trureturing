"""Run the two-module serial build from the exact aggregate-free host's guide and profile."""
from pathlib import Path
import hashlib
import json
import os
import platform
import subprocess
import sys
import tempfile
import types

PROFILE = "Meta/serial-lean/mise.toml"
LOAD = {"serial_host_projection.py":"host_projection.py","serial_host_verifier.py":"verify_final.py"}
RUNNERS={("Linux","aarch64"):"ubuntu-24.04-arm",("Darwin","arm64"):"macos-26"}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def modules():
    here=Path(__file__).resolve().parent
    return {name:(here/name if (here/name).is_file() else here.parent/"host-delivery"/original).read_bytes()
            for name,original in LOAD.items()}


def measure(reference):
    sources=modules()
    assert {name:digest(raw) for name,raw in sources.items()}==reference["observer_inputs"]
    hp=types.ModuleType("host_projection")
    hp.__file__=__file__
    exec(compile(sources["serial_host_projection.py"],"host_projection.py","exec"),hp.__dict__)
    original=sys.modules.get("host_projection")
    sys.modules["host_projection"]=hp
    try:
        code=sources["serial_host_verifier.py"].decode()
        def replace(old,new):
            nonlocal code
            if code.count(old)!=1:raise ValueError("serial qualification changed at "+old)
            code=code.replace(old,new)
        replace('    require(sha((host / LOCK).read_bytes()) == candidate["lock_sha256"]\n'
                '            and load(host / LOCK) == candidate["pin"], "original Tools lock differs")',
                '    require(not os.path.lexists(host/LOCK) and not os.path.lexists(host/"tools"), "retired source has aggregate inputs")')
        replace('paths = sorted(set(LOCKED_INPUTS) | set(protected))','paths = sorted((set(LOCKED_INPUTS) | set(protected)) - {LOCK})')
        start=code.index('    if mode == "retired":\n        git(root, "rm"')
        end=code.index('    dependencies = prepare_locked_sources(root, env)',start)
        code=code[:start]+'    require(mode == "retired" and not os.path.lexists(active_lock), "retired fixture has an aggregate lock")\n'+code[end:]
        scope={"__name__":"_retired_serial_lean","__file__":__file__}
        exec(compile(code,"serial_host_verifier.py","exec"),scope)
        return scope
    finally:
        if original is None:sys.modules.pop("host_projection",None)
        else:sys.modules["host_projection"]=original


def verify_evidence(payload,output,reference):
    assert payload["revision"]==reference["retired"] and payload["tree"]==reference["tree"]
    assert payload["inputs"]==reference["candidate"]["inputs"] and payload["runner"]==RUNNERS[payload["system"],payload["arch"]]
    module=measure(reference)
    raw=module["verify_evidence"](Path(output)/"serial",reference["candidate"],reference["historical"],payload["runner"],"retired")
    assert raw["head"]==payload["revision"] and raw["tree"]==payload["tree"] and raw["phases"]==payload["records"]
    assert raw["tracked"]==["D5/A.lean","D5/B.lean"] and "Meta/tools-release.json" not in raw["source_inputs"]
    return payload


def qualify_checkout(root,output,reference):
    root,output=Path(root).resolve(),Path(output).resolve()
    assert not os.path.lexists(root/"Meta/tools-release.json") and not os.path.lexists(root/"tools")
    assert root not in output.parents and root!=output
    output.mkdir(parents=True)
    system,arch=platform.system(),platform.machine()
    runner=RUNNERS[system,arch]
    module=measure(reference)
    assert subprocess.check_output(["git","-C",root,"rev-parse","HEAD","HEAD^{tree}"],text=True).splitlines()==[reference["retired"],reference["tree"]]
    with tempfile.TemporaryDirectory(dir=output.parent) as scratch:
        result=module["qualify"](root,output/"serial",Path(scratch)/"qualification",runner,"retired",reference["candidate"],reference["historical"])
    payload=dict(revision=result["head"],tree=result["tree"],inputs=reference["candidate"]["inputs"],system=system,
                 arch=arch,runner=runner,records=result["phases"])
    verify_evidence(payload,output,reference)
    module["save"](output/"serial-lean-verified.json",payload)
    return payload
