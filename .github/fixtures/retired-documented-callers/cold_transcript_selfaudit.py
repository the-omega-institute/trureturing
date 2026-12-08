"""Replay the guide command and the two immutable script releases on generated transcripts."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import subprocess
import tarfile
import tempfile

PROFILE = ".config/mise/conf.d/transcript-selfaudit.toml"
DOC = "CLAUDE.md"
LOCK = "Meta/tools-release.json"
SCRIPT = "tools/scripts/agent/selfaudit.sh"
PROGRAM = "trureturing-transcript-selfaudit"
TOOL = "http:" + PROGRAM
ARCHIVES = {
    "226":("v0.1.1-pr.226.346.g0a658f91eff9","52225403dac10bdc180239ddd139fea5f1e82e6efff4ef2bf6fef929096b8a40"),
    "229":("v0.1.1-pr.229.347.gae0a5e284599","0e9dee83bcc8a134be601e34d3eb8ad2df94bbf68c206de55a52f442e4205b52"),
}
SCRIPT_SHA = "313068d2e25587ad4963a11e993058d7959d7772226546d11303c488f46b8490"
CASES = {"selftest":["--selftest"],"explicit":["selected.jsonl"],"last-one":["selected.jsonl","1"],
         "latest":[], "missing":["absent.jsonl"]}
PHASES = ("226","229","selected","cold","bad-checksum","withdrawn","restored")


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def guided(root):
    guide = (root/DOC).read_text()
    line, = [text for text in guide.splitlines() if "每次反思必跑" in text]
    command, = [text for text in re.findall(r"`([^`]+)`", line) if TOOL in text]
    argv = shlex.split(command)
    assert argv == ["mise","--quiet","exec",TOOL,"--",PROGRAM] and SCRIPT not in line
    return argv


def transcripts(directory):
    def shell(cmd, bg=False):
        return {"type":"tool_use","name":"Bash","input":{"command":cmd,"run_in_background":bg}}
    def write(path, entries):
        path.write_text("".join(json.dumps({"message":{"content":[e]}})+"\n" for e in entries))
    older, latest = directory/"selected.jsonl", directory/"latest.jsonl"
    write(older, [shell("make test"), shell("printf done &"), shell("wait"), shell("make test", True),
                  {"type":"tool_use","name":"TaskOutput","input":{"block":True}}])
    write(latest, [shell("printf ok")])
    os.utime(older,(100,100))
    os.utime(latest,(200,200))


def verify_evidence(result, dest, reference=None):
    assert result["system"] in ("Linux", "Darwin") and result["arch"] in ("aarch64","arm64")
    assert result["guide_argv"] == ["mise","--quiet","exec",TOOL,"--",PROGRAM]
    assert not result["cold_had_lock"] and not result["cold_had_tools"]
    phases = PHASES if reference is None else PHASES[2:]
    assert set(result["records"]) == set(phases)
    if reference is None:
        assert result["script_sha256"] == SCRIPT_SHA
        assert result["original_archives"] == {n:pin[1] for n,pin in ARCHIVES.items()}
        original = None
    else:
        assert result["revision"] == reference["retired"] and result["inputs"] == reference["inputs"]
        assert result["original_archives"] == {} and result["script_sha256"] is None
        original = {case: tuple(observed) for case,observed in reference["cases"].items()}
    for phase in phases:
        observations = result["records"][phase]
        refusal = phase in ("withdrawn", "bad-checksum")
        assert set(observations) == ({"selftest"} if refusal else set(CASES))
        actual = {}
        for case, row in observations.items():
            streams = {}
            for ext in ("stdout", "stderr"):
                raw = (dest/(phase+"-"+case+"."+ext)).read_bytes()
                assert digest(raw) == row[ext]
                streams[ext] = raw
            if refusal:
                assert row["exit"] != 0 and not streams["stdout"]
                if phase == "bad-checksum":
                    assert b"checksum" in streams["stderr"].lower()
                continue
            assert row["exit"] == (2 if case=="missing" else 0)
            if case == "selftest":
                assert b"SELFTEST_PASS cases=15 failed=0" in streams["stdout"].splitlines()
            if case == "explicit":
                assert streams["stdout"].startswith(b"bash_calls=4 viol_i_amp_no_wait=1")
                assert b"viol_ii_foreground_long=1 viol_iii_extra_wait_channel=1" in streams["stdout"]
                assert b"TaskOutput block=true" in streams["stderr"]
            if case == "missing":
                assert b"SELFAUDIT_TRANSCRIPT_NOT_FOUND" in streams["stderr"]
            actual[case] = (row["exit"], row["stdout"], row["stderr"])
        if not refusal:
            if original is None:
                original=actual
            assert actual == original, phase


def qualify_host(root, output, reference=None):
    root, output = Path(root).resolve(), Path(output).resolve()
    output.mkdir(exist_ok=True, parents=True)
    command = guided(root)
    profile = root/PROFILE
    config = profile.read_bytes()
    lock = root/LOCK
    lock_content = lock.read_bytes() if lock.exists() else None
    assert (lock_content is None) == (reference is not None) and not (root/"tools").exists()
    records = {}
    with tempfile.TemporaryDirectory(dir=output) as scratch:
        temp = Path(scratch)
        fixtures = temp/"inputs"
        fixtures.mkdir()
        transcripts(fixtures)
        def env(name):
            return os.environ | {"CLAUDE_PROJECT_DIR":str(fixtures), "MISE_DATA_DIR":str(temp/name/"data"),
                "MISE_STATE_DIR":str(temp/name/"state"), "MISE_CACHE_DIR":str(temp/name/"cache"),
                "MISE_TRUSTED_CONFIG_PATHS":str(root), "MISE_CEILING_PATHS":str(root.parent),
                "MISE_AUTO_INSTALL":"0", "MISE_YES":"1", "PYTHONDONTWRITEBYTECODE":"1"}
        def install(environment):
            return subprocess.run(["mise","--quiet","install",TOOL],cwd=root,env=environment,capture_output=True,timeout=600)
        def measure(phase, argv, environment, refusal=False):
            cases = {"selftest":CASES["selftest"]} if refusal else CASES
            rows = {}
            for case, args in cases.items():
                args = [str(fixtures/p) if p == "selected.jsonl" else p for p in args]
                p = subprocess.run([*argv,*args],cwd=root,env=environment,capture_output=True,timeout=300)
                rows[case] = {"exit":p.returncode}
                for ext, raw in (("stdout",p.stdout),("stderr",p.stderr)):
                    (output/(phase+"-"+case+"."+ext)).write_bytes(raw)
                    rows[case][ext] = digest(raw)
            records[phase]=rows
        historical = ARCHIVES if reference is None else {}
        for edition, (tag, checksum) in historical.items():
            directory = temp/edition
            directory.mkdir()
            subprocess.run(["gh","release","download",tag,"-R","the-omega-institute/trureturing-tools",
                            "--pattern","trureturing-tools.tar.gz","--dir",directory], check=True)
            archive = directory/"trureturing-tools.tar.gz"
            assert digest(archive.read_bytes()) == checksum
            with tarfile.open(archive) as tar:
                script = tar.extractfile(SCRIPT).read()
            assert digest(script) == SCRIPT_SHA
            old = directory/"selfaudit.sh"
            old.write_bytes(script)
            measure(edition, ["bash",str(old)], env(edition))
        selected=env("selected")
        ready=install(selected)
        assert ready.returncode == 0, ready.stderr
        measure("selected", command, selected)
        try:
            if lock_content is not None:
                lock.unlink()
            cold_had_lock, cold_had_tools = lock.exists(), (root/"tools").exists()
            assert not cold_had_lock and not cold_had_tools
            cold = env("cold")
            ready = install(cold)
            assert ready.returncode == 0, ready.stderr
            measure("cold", command, cold)
            damaged, count = re.subn(rb'(checksum = "sha256:)[0-9a-f]{64}',lambda m:m[1]+b'0'*64,config)
            assert count == 3
            profile.write_bytes(damaged)
            measure("bad-checksum",command,env("bad")|{"MISE_AUTO_INSTALL":"1"},True)
            profile.unlink()
            measure("withdrawn",command,env("no-profile")|{"MISE_OFFLINE":"1"},True)
        finally:
            profile.write_bytes(config)
            if lock_content is not None:
                lock.write_bytes(lock_content)
        measure("restored", command, selected)
    git = lambda *args: subprocess.check_output(["git","-C",root,*args],text=True).strip()
    assert not git("status","--porcelain")
    result={"revision":git("rev-parse","HEAD"),"inputs":{path:digest((root/path).read_bytes()) for path in (PROFILE,DOC)},
            "system":platform.system(),"arch":platform.machine(),"guide_argv":command, "records":records,
            "script_sha256":SCRIPT_SHA if historical else None,"original_archives":{n:v[1] for n,v in historical.items()},
            "cold_had_lock":cold_had_lock,"cold_had_tools":cold_had_tools}
    verify_evidence(result,output,reference)
    return result

def qualify_checkout(root, output, reference):
    proof = qualify_host(root,output,reference)
    (output/"transcript-selfaudit-verified.json").write_text(json.dumps(proof,indent=2)+"\n")
    return proof
