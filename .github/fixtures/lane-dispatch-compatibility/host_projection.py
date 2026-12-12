"""Project the independent renderer and the ordinary waiter's selection onto their declared host pins."""
import json,re,tomllib
PROFILE="Meta/research-seat-attempt/mise.toml"
REGISTRY="Meta/FILEMAP.toml"
AGGREGATE="Meta/tools-release.json"
TOOL="http:trureturing-seat-attempt"
def profile(release, archives="trureturing-seat-attempt"):
    lines=["# Source "+release["source"],f'[tools."{TOOL}"]',f'version = "{release["tag"].split("-v",1)[1]}"','strip_components = 0','bin_path = "."']
    for target,platform in {"macos-arm64":"macos-aarch64","linux-arm64":"linux-aarch64","linux-x64":"linux-x86_64"}.items():
        name=f"{archives}-{platform}.tar.gz";digest=release["assets"][name]
        assert re.fullmatch("[0-9a-f]{64}",digest)
        url=release["url"].replace("/releases/tag/","/releases/download/")+"/"+name
        lines+=["",f'[tools."{TOOL}".platforms.{target}]',f'url = "{url}"',f'checksum = "sha256:{digest}"']
    return "\n".join(lines)+"\n"
def change(read,release,preview):
    manifest=read(REGISTRY);lines=manifest.splitlines(keepends=True)
    registered=any(row["pattern"]==PROFILE for row in tomllib.loads(manifest)["files"])
    if registered:
        assert read(PROFILE)==profile(release)
        changes={}
    else:
        sample="Meta/frozen-membership/mise.toml"
        ref,=[line for line in lines if 'pattern = "'+sample+'"' in line]
        index=next(i for i,line in enumerate(lines) if line.startswith('  { pattern = "Meta/')               and line.split('"')[1]>PROFILE)
        lines.insert(index,ref.replace(sample,PROFILE))
        updated="".join(lines)
        assert {r["pattern"] for r in tomllib.loads(updated)["files"]}-{r["pattern"] for r in tomllib.loads(manifest)["files"]}=={PROFILE}
        changes={REGISTRY:updated,PROFILE:profile(release)}
    if preview:
        from hashlib import sha1
        current=read(AGGREGATE).encode()
        assert sha1(f"blob {len(current)}\0".encode()+current).hexdigest()==preview["previous_pin"]
        changes[AGGREGATE]=json.dumps({name:preview[name] for name in ("version","sha256","source_sha","previous_pin")},indent=2)+"\n"
    return changes
