from pathlib import Path
import hashlib
import json
import os
import platform
import re
import subprocess
import tempfile

GUIDE="docs/CONTRIBUTING.md"
SPEC="docs/develop/spec/golden-ledger-repo-spec.md"
RUNNERS={("Linux","aarch64"):"ubuntu-24.04-arm",("Darwin","arm64"):"macos-26"}
REPLAYS={"226":("0a658f91eff9817229c49edb17493205a8c4a109",52),"229":("ae0a5e284599a346f13c5322746dcb4fe832145b",51)}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def verify_checkout_sdk(policy, version):
    # Both documented source tags contain this global.json.
    assert digest(policy) == "deac4d0f5e8f1dd066d7992c59194317ec7646374b6962cc51d8fbcca11ed3b9"
    sdk = json.loads(policy)["sdk"]
    assert sdk["rollForward"] == "latestMinor" and sdk["allowPrerelease"] is False
    assert re.fullmatch(r"(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)", version)
    selected = tuple(map(int, version.split(".")))
    minimum = tuple(map(int, sdk["version"].split(".")))
    assert selected[0] == minimum[0] and selected >= minimum


def verify_phase_evidence(payload,dest):
    dest=Path(dest)
    assert (payload["system"],payload["arch"]) in RUNNERS
    assert payload["aggregate_withdrawn"] and payload["historical_184"]
    assert set(payload["records"])==set(REPLAYS)
    for edition,row in payload["records"].items():
        assert (row["revision"],row["projects"])==REPLAYS[edition]
        if "sdk_policy" in row:
            policy = (dest/(edition+"-global.json")).read_bytes()
            version = (dest/(edition+"-sdk.stdout")).read_text().strip()
            assert digest(policy) == row["sdk_policy"] and version == row["sdk"]
            verify_checkout_sdk(policy, version)
        else:
            assert row["sdk"]=="10.0.404"  # Original fixed and ordinary job archives.
        assert set(row["phases"])=={"original","wrong-project","restored"}
        for phase,record in row["phases"].items():
            out=(dest/(edition+"-"+phase+".stdout")).read_bytes()
            err=(dest/(edition+"-"+phase+".stderr")).read_bytes()
            assert (digest(out),digest(err))==(record["stdout"],record["stderr"])
            if phase=="wrong-project":
                assert record["exit"]==2 and b"MSB1009" in out+err and b"Missing-Project.csproj" in out+err
            else:
                assert record["exit"]==0 and b"Build succeeded." in out and b"0 Warning(s)" in out and b"0 Error(s)" in out
                assert len(set(re.findall(rb"^  (.+?) -> .+/bin/Release/net10.0/",out,re.M)))==row["projects"]


def build_invocation(spec, doc):
    row = ("| 完整 .NET 解决方案构建 | 在独立工具仓的固定提交运行 `make -C tools dotnet`。"
           "[获取固定源码并构建](../../CONTRIBUTING.md#build-the-managed-tools-solution) |")
    assert [line for line in spec.splitlines() if line.startswith("| 完整 .NET 解决方案构建 |")] == [row]
    section, = re.findall(r"(?ms)^### Build the managed tools solution\n(.*?)(?=^#{1,3} |\Z)", doc)
    snippet,=re.findall(r"(?ms)^```sh\n(tools_tag=.+?)\n```$",section)
    pins={k:(tag,sha,int(count)) for k,tag,sha,count in re.findall(r"^\| #(\d+) \| `([^\s`]+)` \| `([a-f0-9]{40})` \| (\d+) \|$",section,re.M)}
    assert set(pins)==set(REPLAYS)
    assert all(pins[k][1:]==v for k,v in REPLAYS.items())
    assert pins["226"][0] == "v0.1.1-pr.226.346.g0a658f91eff9"
    assert pins["229"][0] == "v0.1.1-pr.229.347.gae0a5e284599"
    assert snippet.splitlines()[:2]==["tools_tag="+pins["229"][0],"tools_commit="+pins["229"][1]]
    return snippet, pins


def qualify_host(root,output):
    root=Path(root).resolve()
    dest=Path(output).resolve()
    dest.mkdir(exist_ok=True,parents=True)
    doc=(root/GUIDE).read_text()
    snippet,pins=build_invocation((root/SPEC).read_text(), doc)
    records={}
    with tempfile.TemporaryDirectory(dir=root.parent) as scratch:
        temp=Path(scratch)
        moved=[]
        try:
            for i,path in enumerate(("tools","Meta/tools-release.json","build/tools-releases")):
                src=root/path
                if src.is_symlink() or src.exists():
                    dst=temp/("old-"+str(i))
                    src.rename(dst)
                    moved.append((dst,src))
            absent=all(not os.path.lexists(root/path) for path in ("tools","Meta/tools-release.json","build/tools-releases"))
            assert absent
            checkout=root.parent/"trureturing-tools-build"
            assert not os.path.lexists(checkout)
            for edition,(tag,sha,count) in pins.items():
                code=snippet if edition=="229" else "\n".join(["tools_tag="+tag,"tools_commit="+sha,*snippet.splitlines()[2:]])
                phases={}
                def run(phase,command,cwd):
                    result=subprocess.run(command,cwd=cwd,capture_output=True,timeout=1200)
                    for ext,raw in (("stdout",result.stdout),("stderr",result.stderr)):
                        (dest/(edition+"-"+phase+"."+ext)).write_bytes(raw)
                    phases[phase]=dict(exit=result.returncode,stdout=digest(result.stdout),stderr=digest(result.stderr))
                    if phase!="wrong-project" and result.returncode:
                        raise RuntimeError((result.returncode,result.stdout[-1000:],result.stderr[-1000:]))
                run("original",["sh","-ec",code],root)
                rev=subprocess.check_output(["git","rev-parse","HEAD"],cwd=checkout,text=True).strip()
                policy = (checkout/"global.json").read_bytes()
                (dest/(edition+"-global.json")).write_bytes(policy)
                sdk_output = subprocess.check_output(["dotnet","--version"], cwd=checkout/"tools")
                (dest/(edition+"-sdk.stdout")).write_bytes(sdk_output)
                sdk = sdk_output.decode().strip()
                verify_checkout_sdk(policy, sdk)
                sln=(checkout/"tools/StrataLint.sln").read_bytes()
                projects=sum(line.startswith(b"Project(") and b".csproj" in line for line in sln.splitlines())
                run("wrong-project",["make","-C","tools","dotnet","DOTNET_PROJECT=tools/Missing-Project.csproj"],checkout)
                run("restored",["make","-C","tools","dotnet"],checkout)
                records[edition]=dict(revision=rev,sdk=sdk,sdk_policy=digest(policy),projects=projects,solution=digest(sln),phases=phases)
                checkout.rename(temp/edition)
        finally:
            for dst,src in reversed(moved):
                dst.rename(src)
    payload={"revision":subprocess.check_output(["git","rev-parse","HEAD"],cwd=root,text=True).strip(),
             "system":platform.system(),"arch":platform.machine(),"aggregate_withdrawn":absent,
             "historical_184":"refs/tags/v0.1.1-pr.184.317.g9ffed006c613" in doc,
             "inputs":{p:digest((root/p).read_bytes()) for p in (GUIDE,SPEC)},"records":records}
    verify_phase_evidence(payload,dest)
    return payload


PROFILE=GUIDE
def qualify_checkout(root,output,reference):
    root=Path(root).resolve()
    dest=Path(output).resolve()
    revision=subprocess.check_output(["git","-C",root,"rev-parse","HEAD"],text=True).strip()
    assert revision==reference["retired"] and not subprocess.check_output(["git","-C",root,"ls-tree","HEAD","--","tools","Meta/tools-release.json"])
    assert not any(os.path.lexists(root/p) for p in ("tools","Meta/tools-release.json","build/tools-releases"))
    payload=qualify_host(root,dest)
    payload["reference"]={key:reference[key] for key in ("base","retired","historical")}
    verify_evidence(payload,dest,reference)
    (dest/"managed-build-reference-verified.json").write_text(json.dumps(payload,indent=2)+"\n")
    return payload

def verify_evidence(payload,dest,reference):
    verify_phase_evidence(payload,dest)
    assert payload["revision"]==reference["retired"] and payload["inputs"]==reference["inputs"]
    assert payload["reference"]=={key:reference[key] for key in ("base","retired","historical")}
    runner=RUNNERS[payload["system"],payload["arch"]]
    assert set(reference["platforms"][runner])=={"fixed","ordinary"}
    for edition,row in payload["records"].items():
        old=reference["historical"][edition+"-"+runner]
        assert (row["projects"],row["solution"],row["revision"])==(old["projects"],old["solution"],old["source"])
