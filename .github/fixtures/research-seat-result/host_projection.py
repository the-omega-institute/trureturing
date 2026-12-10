import hashlib,json
from pathlib import Path
import sys
PROFILE="Meta/research-seat-attempt/mise.toml"
AGGREGATE="Meta/tools-release.json"
TOOL="http:trureturing-seat-attempt"

def profile(release):
    lines=["# Source "+release["source"],f'[tools."{TOOL}"]',f'version = "{release["tag"].split("-v",1)[1]}"','strip_components = 0','bin_path = "."']
    for target,platform in {"macos-arm64":"macos-aarch64","linux-arm64":"linux-aarch64","linux-x64":"linux-x86_64"}.items():
        name=f"trureturing-seat-attempt-{platform}.tar.gz"
        lines+=["",f'[tools."{TOOL}".platforms.{target}]',f'url = "{release["url"].replace("/releases/tag/","/releases/download/")}/{name}"',f'checksum = "sha256:{release["assets"][name]}"']
    return "\n".join(lines)+"\n"

def change(read,release,previous,preview):
    manifest=read("Meta/FILEMAP.toml")
    import tomllib
    registered={r['pattern'] for r in tomllib.loads(manifest)['files']}
    changes={PROFILE:profile(release)}
    if PROFILE in registered:
        assert read(PROFILE)==profile(previous)
    else:
        sample="Meta/frozen-membership/mise.toml"
        lines=manifest.splitlines(keepends=True)
        row,=[line for line in lines if 'pattern = "'+sample+'"' in line]
        insert=next(i for i,line in enumerate(lines) if line.startswith('  { pattern = "Meta/') and line.split('"')[1]>PROFILE)
        lines.insert(insert,row.replace(sample,PROFILE))
        new=''.join(lines)
        assert {r['pattern'] for r in tomllib.loads(new)['files']}-registered=={PROFILE}
        changes["Meta/FILEMAP.toml"]=new
    if preview:
        old=read(AGGREGATE).encode()
        assert hashlib.sha1(f"blob {len(old)}\0".encode()+old).hexdigest()==preview["previous_pin"]
        changes[AGGREGATE]=json.dumps({n:preview[n] for n in ("version","sha256","source_sha","previous_pin")},indent=2)+"\n"
    return changes
