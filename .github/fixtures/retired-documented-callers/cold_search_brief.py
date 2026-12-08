"""Run the two released commands against the historical Markdown recorded on this platform."""
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import platform
import re
import runpy
import subprocess
import tempfile
from zipfile import ZipFile

PROFILE = ".config/mise/conf.d/search-brief.toml"
GUIDE = "CLAUDE.md"
SKILL = "skills/autonomous-research/SKILL.md"
RUNNERS = {("Darwin", "arm64"): "macos-26", ("Linux", "aarch64"): "ubuntu-24.04-arm"}
BASE = "http:trureturing-search-brief"
SCRIBE = "http:trureturing-scribe-search-brief"
CASES = {"deep":0, "quick":0, "codex-deep":0, "codex-quick":0, "missing":11, "invalid":13, "failed-query":16, "restored":0}
ARGS = {"deep":["research-seat", None, "deep"], "quick":["nyxid-oracle:research", None, "quick", "2611-2612"],
        "codex-deep":["A","1","deep"], "codex-quick":["A","1","quick","2611-2612"],
        "missing":["A","1","deep"], "invalid":["A","1","other"], "failed-query":["A","1","quick","2611"],
        "restored":["A","1","quick","2611-2612"]}
def digest(raw):
    return sha256(raw).hexdigest()

def read_qualified(record):
    raw = subprocess.check_output(["gh","api","--allow-escape-sequences",
                "repos/the-omega-institute/trureturing/actions/artifacts/"+str(record["artifact"])+"/zip"])
    assert "sha256:"+digest(raw)==record["digest"]
    return ZipFile(io.BytesIO(raw))

def expected_markdown(archive, name, checkout, results):
    raw=archive.read("229/"+name+".md")
    assert raw==archive.read("226/"+name+".md")==archive.read("selected/"+name+".md")
    if name in ("codex-deep","codex-quick","restored"):
        for pattern, actual in [(rb"Write nothing outside `([^`]+)`; make no commits", results),
                                (rb"Your worktree `([^`]+)` is a detached checkout", checkout)]:
            matches=list(re.finditer(pattern,raw))
            assert matches, (name,pattern)
            start,end=matches[0].span(1)
            raw=raw[:start]+os.fsencode(actual)+raw[end:]
    return raw

def stdout_for(key, content, out, dev):
    if CASES[key]:
        return b""
    if key in ("quick","deep"):
        return f"RENDERED track={key} out={out} sha={dev} bytes={len(content)}\n".encode()
    return f"{out} {len(content.decode())}\n".encode()

def qualify_checkout(root, output, reference):
    root,output=Path(root).resolve(),Path(output).resolve()
    output.mkdir(parents=True,exist_ok=True)
    inputs={key:digest((root/key).read_bytes()) for key in reference["inputs"]}
    revision=subprocess.check_output(["git","-C",root,"rev-parse","HEAD"],text=True).strip()
    assert (revision,inputs)==(reference["retired"],reference["inputs"])
    assert not any((root/path).exists() for path in ("tools","build/tools-releases","Meta/tools-release.json"))
    guide=(root/GUIDE).read_text()
    def command(usage):
        hit,=re.findall(r"`(mise exec [^`\n]+) "+re.escape(usage)+r"`",guide)
        return hit.split()
    pos=command("SEAT_ID OUT [deep|quick] [WINDOW]")
    cod=command("LETTER ROUND [deep|quick] [WINDOW]")
    assert pos==["mise","exec",BASE,"--","trureturing-search-brief"] and cod==["mise","exec",BASE,SCRIBE,"--","trureturing-scribe","codex-search"]
    record=reference["platforms"][RUNNERS[(platform.system(),platform.machine())]]
    with read_qualified(record) as archive, tempfile.TemporaryDirectory(dir=output.parent) as folder:
        historical=json.loads(archive.read("result.json"))
        assert historical["revision"]==reference["ordinary_head"]
        dev=historical["dev"]
        tmp=Path(folder); session=tmp/"session"; briefs=session/"briefs"; briefs.mkdir(parents=True)
        positions={key:briefs/("position.md" if key in ("deep","quick") else "codex-search-A-r1.md") for key in CASES}
        for q,sha in historical["queries"].items():
            assert q in ("Preregister.json","preregistration.json")
            raw=archive.read("queries/"+q); assert digest(raw)==sha
            (tmp/q).write_bytes(raw)
        row=json.loads((tmp/"Preregister.json").read_bytes())[0]
        excluded=session/"excluded.md"
        excluded.write_text("#"+str(row["number"])+" "+row["title"]+"\n")
        bindir=tmp/"bin";bindir.mkdir()
        shim=bindir/"gh"
        shim.write_text("""#!/usr/bin/env python3
import sys,json,os
from pathlib import Path
a=sys.argv[1:]
assert a[:5]==['issue','list','--state','open','--search'] and a[6:11]==['--limit','500','--json','number,title','--jq'] and len(a)==12
q=a[5].split()[0]; assert q in ('Preregister','preregistration') and a[5]==q+' in:title'
if q=='preregistration' and os.environ.get('BRIEF_FAIL_QUERY'):sys.exit(7)
for row in json.loads((Path(os.environ['BRIEF_QUERIES'])/(q+'.json')).read_bytes()):print('#'+str(row['number'])+' '+row['title'])
""")
        shim.chmod(0o755)
        frozen=tmp/"frozen.git"
        subprocess.run(["git","init","--bare","-q",frozen],check=True)
        subprocess.run(["git","-C",frozen,"fetch","--quiet","--no-tags","--depth=1",
                        "https://github.com/the-omega-institute/trureturing.git",dev+":refs/heads/dev"],check=True)
        subprocess.run(["git","-C",root,"fetch","--quiet","--no-tags","--depth=1",str(frozen),dev+":refs/remotes/origin/dev"],check=True)
        original=subprocess.check_output(["git","-C",root,"remote","get-url","origin"],text=True).strip()
        env=os.environ|dict(GIT_CONFIG_COUNT="1",GIT_CONFIG_KEY_0="url."+str(frozen)+".insteadOf",GIT_CONFIG_VALUE_0=original,
                MISE_DATA_DIR=str(tmp/"mise-data"),MISE_CACHE_DIR=str(tmp/"mise-cache"),MISE_STATE_DIR=str(tmp/"mise-state"),
                MISE_TRUSTED_CONFIG_PATHS=str(root),MISE_CEILING_PATHS=str(root.parent),
                BRIEF_QUERIES=str(tmp),OP_SCRATCH=str(session),OP_SEARCH_WORKTREE=str(root),OP_SEARCH_OUTPUT_DIR=str(tmp/"results"),
                OP_CODEX_EXCLUSIONS=str(excluded),OP_NAME_PREFIX="host-",PATH=str(bindir)+os.pathsep+os.environ["PATH"])
        observations={}
        def trial(key,phase):
            dest=positions[key];dest.write_bytes(b"already written\n")
            call=pos if key in ("deep","quick") else cod
            args=[str(dest) if arg is None else arg for arg in ARGS[key]]
            extra={"OP_CODEX_EXCLUSIONS":""} if key=="missing" else {"BRIEF_FAIL_QUERY":"1"} if key=="failed-query" else {}
            proc=subprocess.run(call+args,cwd=root,env=env|extra,capture_output=True,timeout=240)
            assert proc.returncode==CASES[key],(phase,key,proc.returncode,proc.stderr[-4000:])
            expected=expected_markdown(archive,key,root,tmp/"results")
            assert dest.read_bytes()==expected and proc.stdout==stdout_for(key,expected,dest,dev),(key,phase)
            prefix=phase+"-"+key
            (output/(prefix+".md")).write_bytes(expected);(output/(prefix+".stdout")).write_bytes(proc.stdout)
            observations[prefix]=dict(exit=proc.returncode,markdown=digest(expected),stdout=digest(proc.stdout))
        for key in CASES:trial(key,"selected")
        helpers=runpy.run_path(str(Path(__file__).with_name("qualify_brief.py")))
        edges=helpers["edge_cases"](root,cod,env,positions["codex-quick"],output/"edges")
        helpers["verify_edges"](edges,output/"edges")
        for name,case in [("read-only","invalid"),("writable","codex-quick"),("link-parent","codex-deep"),("missing-gh","invalid"),("recovered","codex-quick")]:
            expected=expected_markdown(archive,case,root,tmp/"results")
            assert expected==(output/"edges"/(name+".md")).read_bytes()
            assert edges[name]["exit"]==historical["edges"]["229"][name]["exit"] and edges[name]["mode"]==historical["edges"]["229"][name]["mode"]

        p=root/PROFILE;current=p.read_bytes();old,sep,_=current.rpartition(b"\n# Source ");assert sep
        try:
            p.write_bytes(old)
            original_data=env["MISE_DATA_DIR"];env["MISE_DATA_DIR"]=str(tmp/"rollback-mise")
            trial("quick","withdrawn");dest=positions["codex-quick"];dest.write_bytes(b"before withdrawal\n")
            refusal=subprocess.run(cod+ARGS["codex-quick"],cwd=root,env=env,capture_output=True,timeout=180)
            assert refusal.returncode and dest.read_bytes()==b"before withdrawal\n"
        finally:
            p.write_bytes(current);env["MISE_DATA_DIR"]=original_data
        trial("codex-quick","restored");trial("codex-deep","restored")
        result=dict(revision=revision,inputs=inputs,system=platform.system(),arch=platform.machine(),record=record,
                    historical=historical["revision"],dev=dev,checkout=str(root),session=str(session),output_dir=str(tmp/"results"),
                    observations=observations,edges=edges,withdrawn=refusal.returncode)
    verify_evidence(result,output,reference)
    return result

def verify_evidence(payload, output, reference):
    runner=RUNNERS[(payload["system"],payload["arch"])]
    assert payload["record"]==reference["platforms"][runner] and payload["historical"]==reference["ordinary_head"]
    assert (payload["revision"],payload["inputs"])==(reference["retired"],reference["inputs"]) and payload["withdrawn"]!=0
    observed=payload["observations"]
    assert set(observed)=={"selected-"+name for name in CASES}|{"withdrawn-quick","restored-codex-quick","restored-codex-deep"}
    with read_qualified(payload["record"]) as archive:
        prior=json.loads(archive.read("result.json"))
        assert prior["dev"]==payload["dev"]
        helper=Path(__file__).with_name("qualify_brief.py")
        if not helper.is_file():helper=Path(__file__).resolve().parents[1]/"host-delivery/qualify_brief.py"
        runpy.run_path(str(helper))["verify_edges"](payload["edges"],output/"edges")
        for name,key in [("read-only","invalid"),("writable","codex-quick"),("link-parent","codex-deep"),("missing-gh","invalid"),("recovered","codex-quick")]:
            row=payload["edges"][name]
            assert (row["exit"],row["mode"])==(prior["edges"]["229"][name]["exit"],prior["edges"]["229"][name]["mode"])
            expected=expected_markdown(archive,key,payload["checkout"],payload["output_dir"])
            assert (output/"edges"/(name+".md")).read_bytes()==expected
        for name,row in observed.items():
            _,key=name.split("-",1)
            md=expected_markdown(archive,key,payload["checkout"],payload["output_dir"])
            out=Path(payload["session"])/"briefs"/("position.md" if key in ("deep","quick") else "codex-search-A-r1.md")
            printed=stdout_for(key,md,out,payload["dev"])
            assert row==dict(exit=CASES[key],markdown=digest(md),stdout=digest(printed))
            assert (output/(name+".md")).read_bytes()==md and (output/(name+".stdout")).read_bytes()==printed
