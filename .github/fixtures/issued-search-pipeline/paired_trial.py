"""Exercise the installed positional command and its exact output path from outside the host."""
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parent))
from install_search import contract, controls, digest, environment, git, host, install, out, put, renderer, work, wrapper

def main():
    base, head = contract["base"], contract["head"]
    assert platform.machine() in ("arm64", "aarch64")
    assert git("rev-parse", "HEAD").decode().strip() == head
    assert git("diff", "--name-only", base, head).decode().splitlines() == ["Meta/tools-release.json"]
    git("update-ref", "refs/heads/dev", base)
    git("update-ref", "refs/remotes/origin/dev", base)
    caller = work / "outside checkout"
    caller.mkdir()
    put(work / "shims/gh", (controls / "recorded_issues.py").read_bytes(), 0o755)
    env = environment | dict(PATH=str(work/"shims")+os.pathsep+environment["PATH"], SYSTEM_GH=shutil.which("gh"),
        BRIEF_QUERIES=str(controls), GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="url."+str(host)+".insteadOf",
        GIT_CONFIG_VALUE_0=git("remote", "get-url", "origin").decode().strip())
    templates = wrapper.parent / "templates"
    withdrawn = wrapper.parent / "templates-withdrawn"
    states = {}
    def tracks(label, expected=0):
        states[label] = {}
        for track, filename, options in (("deep", "./relative Ω.md", []), ("quick", str(caller/"absolute Ω.md"), ["quick","2611-2612"])):
            target = caller / filename
            target.unlink(missing_ok=True)
            command = ["bash", wrapper, "nyxid-oracle:positional", filename, *options]
            result = subprocess.run(command, cwd=caller, env=env, capture_output=True, timeout=300)
            for stream in ("stdout", "stderr"):
                (out/f"{label}-{track}.{stream}").write_bytes(getattr(result, stream))
            assert result.returncode == expected, (label, track, result.returncode, result.stderr[-1200:])
            if expected:
                assert not target.exists()
                states[label][track] = dict(exit=expected)
                continue
            raw = target.read_bytes()
            assert result.stdout == f"RENDERED track={track} out={filename} sha={base} bytes={len(raw)}\n".encode()
            if label != "original":
                assert raw == (out/f"original-{track}.md").read_bytes()
            (out/f"{label}-{track}.md").write_bytes(raw)
            states[label][track] = dict(exit=0, bytes=len(raw), markdown=digest(raw))
    installs = {"original": install("original", base, contract["previous"], entry=wrapper)}
    tracks("original")
    templates.rename(withdrawn)
    tracks("original-withdrawn", 11)
    withdrawn.rename(templates)
    installs["selected"] = install("selected", head, contract["new"], entry=wrapper)
    assert installs["selected"]["script"] != installs["original"]["script"]
    profile = renderer.read_bytes()
    marker = b'[tools."http:trureturing-scribe-search-brief"]'
    pos, scribe = profile.split(marker)
    scribe = marker + scribe
    assert set(tomllib.loads(pos.decode())["tools"]) == {"http:trureturing-search-brief"}
    assert set(tomllib.loads(scribe.decode())["tools"]) == {"http:trureturing-scribe-search-brief"}
    templates.rename(withdrawn)
    tracks("selected")
    put(renderer, scribe)
    tracks("renderer-withdrawn", 16)
    put(renderer, profile)
    tracks("restored")
    put(renderer, pos)
    tracks("positional-only")
    withdrawn.rename(templates)
    renderer.unlink()
    tracks("legacy-rollback")
    put(renderer, profile)
    assert not git("status", "--porcelain")
    report = dict(controller=os.environ["GITHUB_SHA"], contract=contract, platform=platform.machine(), installs=installs,
        states=states, profile=digest(profile), scribe_only=digest(scribe), positional_only=digest(pos))
    (out / "result.json").write_text(json.dumps(report, indent=2)+"\n")

if __name__ == "__main__":
    main()
