"""Exercise the guide's latest-transcript call and explicitly named transcripts as plain data."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def exercise(argv, cases, env, output=None, state=None):
    def invoke(case, args):
        run = subprocess.run([*argv, *args], capture_output=True, env=env, timeout=45)
        triple = dict(exit=run.returncode)
        for stream in ("stdout", "stderr"):
            data = getattr(run, stream)
            if output is not None:
                (output / f"{state}-0-{case}.{stream}").write_bytes(data)
            triple[stream] = digest(data)
        return triple

    seen = {}
    with tempfile.TemporaryDirectory() as stage:
        env = env | {"CLAUDE_PROJECT_DIR": stage}
        transcript = Path(stage) / "transcript.jsonl"
        for number, (name, row) in enumerate(cases.items(), 1):
            content = {"type": "tool_use", "name": "Bash", "input": {"command": row["command"], "run_in_background": row["background"]}}
            transcript.write_text(json.dumps({"message": {"content": [content]}}, ensure_ascii=False) + "\n")
            key = f"case-{number:02d}"
            seen[key] = invoke(key, [transcript])
            if number == 1:
                seen["latest"] = invoke("latest", [])
                assert seen["latest"] == seen[key]
        seen["selftest"] = invoke("selftest", ["--selftest"])
    return seen
