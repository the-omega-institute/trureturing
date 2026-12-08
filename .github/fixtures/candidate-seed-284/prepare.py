"""Fetch the frozen main commits and authenticated assets used by both native jobs."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

here=Path(__file__).resolve().parent
baseline=json.loads((here/"baseline.json").read_bytes())
parser=argparse.ArgumentParser()
parser.add_argument("--inputs",type=Path,required=True)
parser.add_argument("--output",type=Path,required=True)
parser.add_argument("--candidate-profile",type=Path)
parser.add_argument("--host-commit")
parser.add_argument("--qualification-baseline",type=Path)
args=parser.parse_args()
if args.host_commit: assert re.fullmatch("[a-f0-9]{40}",args.host_commit)
cache=args.inputs.resolve()
cache.mkdir(exist_ok=True,parents=True)
repo=cache/"main"
def git(*parts,data=None):
    subprocess.run(["git","-C",repo,*parts],input=data,check=True)
if not (repo/".git").is_dir():
    subprocess.run(["git","init","--quiet",repo],check=True)
    git("remote","add","origin","https://github.com/the-omega-institute/trureturing.git")
    git("config","remote.origin.promisor","true")
    git("config","remote.origin.partialclonefilter","blob:none")
    git("sparse-checkout","init","--no-cone")
    git("sparse-checkout","set","--no-cone","--stdin",data=b"/Makefile\n/.config/\n/.gitignore\n/lean-toolchain\n/Meta/\n/.github/scripts/install-tools.py\n/.github/actions/lean-cache-produce/action.yml\n")
for revision in [baseline["binding"]["base"],baseline["binding"]["retired"]]+([args.host_commit] if args.host_commit else []):
    if subprocess.run(["git","-C",repo,"--no-lazy-fetch","cat-file","-e",revision+"^{commit}"],capture_output=True).returncode:
        git("fetch","--depth=2","--filter=blob:none","--no-tags","--no-write-fetch-head","origin",revision)
    git("checkout","--quiet","--detach",revision)
def material(tag,file,digest):
    dest=cache/file
    if not dest.is_file():
        subprocess.run(["gh","release","download",tag,"-R","the-omega-institute/trureturing-tools","--pattern",file,"--dir",cache],check=True)
    assert hashlib.sha256(dest.read_bytes()).hexdigest()==digest
    return dest
archive=material(baseline["historical_tools"]["version"],"trureturing-tools.tar.gz",baseline["historical_tools"]["sha256"])
contracts=material(baseline["fixture_release"].rsplit("/",1)[1],"trureturing-cache-publish-contracts.tar.gz",baseline["fixture_release_sha256"])
cmd=[sys.executable,here/"check.py","--git",repo,"--tools",archive,"--contracts",contracts,"--output",args.output]
if args.candidate_profile:cmd.extend(["--candidate-profile",args.candidate_profile])
if args.host_commit:
    profile=cache/"published.toml"
    profile.write_bytes(subprocess.check_output(["git","-C",repo,"show",args.host_commit+":.config/mise/conf.d/trureturing-compiler-cache.toml"]))
    cmd.extend(["--candidate-profile",profile,"--host-commit",args.host_commit])
if args.qualification_baseline:
    cmd.extend(["--qualification-baseline",args.qualification_baseline])
subprocess.run(cmd,check=True)
if args.host_commit:
    import tarfile,tomllib,platform
    current=tomllib.loads(profile.read_text())["tools"]["http:trureturing-compiler-cache"]
    slot="macos-arm64" if platform.system()=="Darwin" else "linux-arm64"
    pin=current["platforms"][slot]
    url=pin["url"]
    match=re.fullmatch(r"https://github.com/the-omega-institute/trureturing-harness-lean/releases/download/(compiler-cache-[A-Za-z.0-9_-]+)/(trureturing-compiler-cache-[A-Za-z.0-9_-]+\.tar\.gz)",url)
    assert match, url
    tag, name=match.groups()
    output=cache/name
    subprocess.run(["gh","release","download",tag,"-R","the-omega-institute/trureturing-harness-lean","--pattern",name,"--dir",cache],check=True)
    digest=hashlib.sha256(output.read_bytes()).hexdigest()
    assert "sha256:"+digest==pin["checksum"]
    source=re.search(r"^# Source ([0-9a-f]{40})\n\[tools\.\"http:trureturing-compiler-cache\"\]",profile.read_text(),re.M)[1]
    with tarfile.open(output) as arc:
        assert arc.extractfile("trureturing-compiler-cache/SOURCE_COMMIT").read().decode().strip()==source
        cli_sha=hashlib.file_digest(arc.extractfile("trureturing-compiler-cache/bin/trureturing-lean-cache-fetch"),"sha256").hexdigest()
    data=Path(os.environ["MISE_DATA_DIR"])/"installs"
    installed=[f for f in data.rglob("trureturing-lean-cache-fetch") if f.is_file() and current["version"] in f.parts]
    assert len(installed)==1 and hashlib.sha256(installed[0].read_bytes()).hexdigest()==cli_sha
    (args.output/"release.json").write_text(json.dumps(dict(source=source,release=tag,asset=name,archive_sha256=digest,installed_sha256=cli_sha,host=args.host_commit),indent=2)+"\n")
