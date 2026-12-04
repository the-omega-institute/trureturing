import hashlib
import json
import subprocess


def verify_host_documents(worktree, pin, project, compiled):
    source = pin["source_sha"]
    endpoint = f"repos/the-omega-institute/trureturing-tools/git/trees/{source}?recursive=1"
    tree = json.loads(subprocess.check_output(["gh", "api", endpoint]))
    assert tree["sha"] == source and not tree["truncated"]
    files = {
        row["path"]: row for row in tree["tree"]
        if row["path"].startswith(project) and row["path"].endswith(".cs")
    }
    assert set(files) == set(compiled), (files.keys() ^ compiled.keys())
    changed = {}
    for name in sorted(files):
        entry = files[name]
        raw = (worktree / name).read_bytes()
        mode = "100755" if (worktree / name).stat().st_mode & 0o111 else "100644"
        git_blob = b"blob " + str(len(raw)).encode() + b"\0" + raw
        assert entry["type"] == "blob" and mode == entry["mode"], name
        assert hashlib.sha1(git_blob).hexdigest() == entry["sha"], name
        digest = hashlib.sha256(raw).hexdigest()
        if digest != compiled[name]:
            changed[name] = {"host_sha256": digest, "compiled_sha256": compiled[name]}
    return {"source": source, "members": len(files), "different_contents": changed}
