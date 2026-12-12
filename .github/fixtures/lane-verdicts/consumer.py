"""Run the documented verdict reader and archived operator on the same five seat directories."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import io
import json
import os
import subprocess
import sys
import tarfile

host, output, fixture = (Path(item).resolve() for item in sys.argv[1:])
binding = json.loads((fixture / "binding.json").read_bytes())
profile = host / "Meta/research-seat-attempt/mise.toml"
config = profile.read_bytes()
assert sha256(config).hexdigest() == binding["profile"]
line, = [text for text in (host / "CLAUDE.md").read_text().splitlines() if text.startswith("mise --quiet -C Meta/research-seat-attempt") and "--lane-verdicts" in text]
pin = json.loads((host / "Meta/tools-release.json").read_bytes())
tool = "http:trureturing-seat-attempt"
runtime = "http:consensus-rnd-seat-runner"
author = json.loads((fixture / "author.json").read_bytes())
env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS":str(host), "MISE_CEILING_PATHS":str(host), "MISE_QUIET":"1", "LC_ALL":"C"}
def call(*args, **kwargs):
    return subprocess.check_output([str(item) for item in args], **kwargs)
def query(*args):
    return call("gh", "api", "--allow-escape-sequences", *args)
api = "repos/the-omega-institute/trureturing-tools/releases/"
release = json.loads(query(api + "tags/" + pin["version"]))
asset, = [row for row in release["assets"] if row["name"] == "trureturing-tools.tar.gz"]
archive = query("-H", "Accept: application/octet-stream", api + "assets/" + str(asset["id"]))
assert sha256(archive).hexdigest() == pin["sha256"] == asset["digest"].removeprefix("sha256:")
cases = []
with TemporaryDirectory() as temporary:
    work = Path(temporary)
    script = work / "tools/scripts/agent/openproblem/lane.sh"
    dispatch = work / "tools/scripts/agent/seat/dispatch.sh"
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as package:
        for dest in [script, dispatch]:
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(package.extractfile(str(dest.relative_to(work))).read())
    original_source=script.read_bytes()
    assert sha256(original_source).hexdigest()==binding["original_entry"]
    paired_source=query("-H","Accept: application/vnd.github.raw+json", "repos/the-omega-institute/trureturing-tools/contents/tools/scripts/agent/openproblem/lane.sh?ref="+binding["paired_tools"]["head"])
    assert sha256(paired_source).hexdigest()==binding["paired_entry"]
    paired=work/"paired"
    paired_script=paired/script.relative_to(work);paired_script.parent.mkdir(parents=True)
    paired_script.write_bytes(paired_source)
    paired_dispatch=paired/dispatch.relative_to(work);paired_dispatch.parent.mkdir(parents=True)
    paired_dispatch.write_bytes(dispatch.read_bytes())
    call("git","init","-q",paired)
    liveprofile=paired/"Meta/research-seat-attempt/mise.toml"
    liveprofile.parent.mkdir(parents=True);liveprofile.write_bytes(config)
    call("git", "init", "-q", work)
    flights = work / "named runs"
    flights.mkdir()
    env.update(LANE_RUNS_ROOT=str(flights), LANE_SCRATCH=str(work), LANE_FLIGHT_PREFIX="documented", SSHX_HOME=str(work/"numeric"))
    env["MISE_TRUSTED_CONFIG_PATHS"]=str(host)+os.pathsep+str(paired)
    def put(seat, attempt, value):
        folder = flights / ("documented-"+seat) / ("attempt-"+attempt)
        folder.mkdir(parents=True, exist_ok=True)
        (folder/"result.json").write_bytes(value if isinstance(value, bytes) else json.dumps(value).encode())
    def outcome(args, cwd, lane):
        proc = subprocess.run(args, cwd=cwd, env=env|{"lane":lane}, capture_output=True)
        return proc.returncode, proc.stdout, proc.stderr
    def selected(lane):
        return outcome(["bash",paired_script,"verdicts",lane],paired,lane)
    def history(lane):
        return outcome(["bash",script,"verdicts",lane],work,lane)
    def compare(lane, scenario):
        passed = selected(lane)
        old = history(lane)
        assert passed == old and passed[0] == 0, (scenario, passed, old)
        cases.append(dict(lane=lane, scenario=scenario, code=passed[0], stdout=passed[1].decode(), stderr=passed[2].decode()))
        return passed
    for lane, field, verdict in [("a030101","status","success"),("a126347","outcome","draft-pr-opened-required-checks-green")]:
        put("probe-"+lane,"1",{"conclusion":{"mathematical_verdict":"propose"}})
        put("b-"+lane,"1",{"conclusion":{field:verdict}})
        assert compare(lane,"published research record")[1].decode().strip()==author[lane]
        if lane=="a030101":
            for seat,number,verdict in [("arch","2","approve"),("qual","7","reject"),("tests","2","approve")]:
                put("rev-"+lane+"-"+seat,number,{"conclusion":{"verdict":verdict}})
            assert compare(lane,"five-seat A030101 review")[1].decode()==json.loads((fixture/"full.json").read_bytes())
    lane="boundary"
    compare(lane,"empty directories")
    put("probe-"+lane,"2",{"conclusion":{"mathematical_verdict":"propose"}})
    put("probe-"+lane,"10",{"conclusion":{"verdict":"out-of-order"}})
    put("b-"+lane,"1",{"conclusion":{"verdict":"","mathematical_verdict":False,"status":"first","outcome":"later"}})
    put("rev-"+lane+"-arch","alpha",b"{broken")
    put("rev-"+lane+"-qual","1",{"conclusion":{"z":0,"e":0,"d":0,"c":0,"b":0}})
    put("rev-"+lane+"-tests","1",{"conclusion":{"result":"稿"*41}})
    compare(lane,"ordered attempts, field selection and Unicode preview")
    put("probe-"+lane,"3",{"conclusion":None})
    put("b-"+lane,"9",{"conclusion":{"result":"稿"*40}})
    put("rev-"+lane+"-arch","z",{})
    put("rev-"+lane+"-qual","2",{"conclusion":{}})
    put("rev-"+lane+"-tests","5",{"conclusion":{"verdict":"approve\n"}})
    expected = compare(lane,"invalid and empty conclusions, preview boundary and trailing newline")

    dispatch_profile = host / "Meta/research-seat-runner"
    if not (dispatch_profile/"mise.toml").is_file():
        dispatch_profile = host/".build-verdicts-runner"
        dispatch_profile.mkdir()
        (dispatch_profile/"mise.toml").write_bytes((fixture/"runner-profile.toml").read_bytes())
    call("mise","-C",dispatch_profile,"install",runtime,env=env)
    runner_root=call("mise","-C",dispatch_profile,"where",runtime,env=env).decode().strip()
    runner=Path(runner_root)/"skills/sshx/scripts/run-codex-worker.sh"
    selection=["mise","--quiet","-C",str(profile.parent),"exec",tool,"--","trureturing-seat-attempt"]
    token="f"*24
    numeric=Path(env["SSHX_HOME"])/token
    (numeric/"attempt-1").mkdir(parents=True)
    first=call(*selection,runner,token,"1",env=env).decode().strip()
    assert first=="2",first
    for number in ["2","10"]:
        folder=numeric/("attempt-"+number)
        folder.mkdir()
        (folder/"result.json").write_text('{"conclusion":{}}')
    latest=call(*selection,"--latest-result",token,env=env).decode().strip()
    assert Path(latest)==numeric/"attempt-10/result.json",latest
    liveprofile.write_bytes((fixture/"previous-profile.toml").read_bytes())
    profile.write_bytes((fixture/"previous-profile.toml").read_bytes())
    try:
        rejected=selected(lane)
        assert rejected[0]!=0 and rejected[1]!=expected[1],rejected
        assert call(*selection,runner,token,"1",env=env).decode().strip()=="3"
        assert history(lane)==expected
    finally:
        profile.write_bytes(config)
        liveprofile.write_bytes(config)
    assert selected(lane)==expected
output.write_text(json.dumps(dict(head=binding["head"],source=binding["release"]["source"],cases=cases,withdrawn=rejected[0],restored=True,first_free=int(first),numeric_latest=10),indent=2)+"\n")
