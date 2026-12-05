"""Pinned 29-case staged compiler HTTP characterization from the precursor flight."""
from copy import deepcopy
from hashlib import sha256
import json
import subprocess

REPO = "the-omega-institute/trureturing"
SRC = "a" * 40
TAG = "lean-modules-" + SRC
OWNER = "lean-modules-" + "b" * 40 + "-part-2"
SCHEMA = "lean-module-shards-v1"


def put(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(data)


def compact(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"))


def digest(data):
    return sha256(data.encode()).hexdigest()


def fixture(case):
    module = "D5.𝛀"
    plan = dict(schema=SCHEMA, source=SRC, version=TAG, mathlib="mathlib", kind="compiler",
                targets={module: dict(shard="D5", key="input", deps=["D5.Init"]),
                         "D5.Init": dict(shard="D5", key="base", deps=[])},
                compiler_dag=dict(coherent=True), lanes=[["D5"]], compiler_version="compiler-input")
    index = {key: deepcopy(plan[key]) for key in
             ("schema", "source", "version", "mathlib", "kind", "targets", "compiler_version")}
    for target in index["targets"].values():
        target["shard"] = "split"
    members = sorted(index["targets"])
    fingerprint = digest(compact([[SCHEMA, "compiler"], "mathlib",
                                  [(name, index["targets"][name]["key"]) for name in members]]))
    shard_sha = "c" * 64
    row = dict(members=members, fingerprint=fingerprint, version=OWNER, asset="D5.tar.gz",
               bytes=123, sha256=shard_sha)
    index.update(compiler_imports_verified=1, shards={"split": row})
    errors = {
        "invalid-plan-kind": "expected a compiler publication plan",
        "invalid-tag": "invalid staged module version",
        "target-mismatch": "staged module inputs differ from publication plan: D5.𝛀",
        "header-mismatch": "staged module index differs from publication plan",
        "input-version-mismatch": "staged publication input version differs from plan",
        "kind-mismatch": "staged module publication kind differs from plan",
        "inventory-mismatch": "staged module shards differ from indexed targets",
        "membership-mismatch": "staged module shards differ from indexed targets",
        "fingerprint-mismatch": "staged module shards differ from indexed targets",
        "unverified-imports": "existing immutable compiler index has no verified import selection",
        "wrong-source": "module index identity differs from its version",
        "bad-candidate-with-final": "module index identity differs from its version",
        "shard-digest": "compiler shard conflicts with the staged index: D5.tar.gz",
        "shard-size": "compiler shard conflicts with the staged index: D5.tar.gz",
        "shard-starter": "compiler shard conflicts with the staged index: D5.tar.gz",
        "duplicate": "duplicate field in generation index",
        "corrupt": "Release asset readback differs from metadata",
        "bad-size": "missing complete module version index: " + TAG,
        "draft-release": "unexpected module Release: " + TAG,
    }
    if case == "invalid-plan-kind":
        plan["kind"] = "report"
    elif case == "invalid-tag":
        plan["version"] += "-part-2"
    elif case == "target-mismatch":
        index["targets"][module]["deps"] = []
    elif case == "header-mismatch":
        index["mathlib"] = "other"
    elif case == "input-version-mismatch":
        index["compiler_version"] = "other"
    elif case == "kind-mismatch":
        del index["kind"]
    elif case == "inventory-mismatch":
        index["shards"]["other"] = {}
    elif case == "membership-mismatch":
        row["members"] = members[::-1]
    elif case == "fingerprint-mismatch":
        row["fingerprint"] = "d" * 64
    elif case in ("unverified-imports", "non-coherent"):
        del index["compiler_imports_verified"]
        if case == "non-coherent":
            plan["compiler_dag"]["coherent"] = False
    elif case in ("wrong-source", "bad-candidate-with-final"):
        index["source"] = "b" * 40

    body = compact(index)
    if case == "duplicate":
        body = body.replace('"kind":"compiler"', '"kind":"compiler","kind":"compiler"')
    digest_ = digest(body)
    asset_size = len(body)
    if case == "corrupt":
        body = body[:-1] + " "
    if case == "bad-size":
        asset_size = 0
    candidate = dict(id=3, name="candidate-index.json", state="uploaded", size=asset_size, digest=f"sha256:{digest_}")
    final = dict(candidate, id=4, name="index.json")
    assets = [candidate]
    chosen = candidate["name"]
    if case in ("in-progress", "fallback"):
        candidate["state"] = "starter"
        if case == "fallback":
            assets.append(final)
            chosen = final["name"]
    elif case in ("precedence", "bad-candidate-with-final"):
        assets.append(final)
    elif case == "absent":
        assets = []
    if case == "bad-candidate-with-final":
        final_body = compact(dict(index, source=SRC))
        final.update(size=len(final_body), digest=f"sha256:{digest(final_body)}")
    shard = dict(id=5, name="D5.tar.gz", state="uploaded", size=123, digest=f"sha256:{shard_sha}")
    if case == "shard-digest":
        shard["digest"] = "sha256:" + "e" * 64
    elif case == "shard-size":
        shard["size"] += 1
    elif case == "shard-starter":
        shard["state"] = "starter"
    prefix = f"https://api.github.com/repos/{REPO}/releases/tags/"
    download = f"https://github.com/{REPO}/releases/download/{TAG}/{chosen}"
    release = dict(tag_name=TAG, id=1, draft=(case == "draft-release"),
                   prerelease=(case == "prerelease"), assets=assets)
    owner = dict(tag_name=OWNER, id=2, draft=False, assets=[] if case == "missing-shard" else [shard])
    missing = [404, '{"status":"404"}']
    routes = {prefix + TAG: missing if case == "missing-release" else [200, compact(release)],
              prefix + OWNER: missing if case == "missing-owner" else [200, compact(owner)],
              download: [200, body]}
    if case == "bad-candidate-with-final":
        routes[download.removesuffix(candidate["name"]) + final["name"]] = [200, final_body]
    error = errors.get(case)
    no_digest = ("absent", "missing-release", "in-progress", "invalid-plan-kind", "invalid-tag",
                 "wrong-source", "corrupt", "duplicate", "bad-size", "draft-release", "bad-candidate-with-final")
    github = "" if case in no_digest else f"candidate_sha256={digest_}\n"
    if error is None:
        complete = case not in ("absent", "missing-release", "in-progress", "missing-shard", "missing-owner")
        github += f"staged_complete={str(complete).lower()}\n"
    return plan, routes, error, github


CASES = (
    "missing-release", "absent", "in-progress", "fallback", "precedence", "complete",
    "non-coherent", "missing-owner", "missing-shard", "invalid-plan-kind", "invalid-tag",
    "target-mismatch", "header-mismatch", "input-version-mismatch", "kind-mismatch",
    "inventory-mismatch", "membership-mismatch", "fingerprint-mismatch", "unverified-imports",
    "wrong-source", "shard-digest", "shard-size", "shard-starter", "duplicate", "corrupt",
    "bad-size", "draft-release", "prerelease", "bad-candidate-with-final",
)


def run(shell, cwd, env, case_dir, label):
    output = case_dir / label
    output.mkdir(parents=True)
    github, trace = output / "github-output", output / "http"
    proc = subprocess.run(["bash", "-e", "-o", "pipefail", "-c", shell], cwd=cwd, env={
        **env, "GITHUB_OUTPUT": str(github), "STAGED_HTTP_TRACE": str(trace)
    }, capture_output=True, text=True, timeout=30)
    result = dict(exit=proc.returncode, stdout=proc.stdout, stderr=proc.stderr,
                  github=github.read_text() if github.exists() else "",
                  reads=trace.read_text().splitlines() if trace.exists() else [])
    put(output / "result.json", compact(result) + "\n")
    return result


def compare(result, error, github):
    assert result["exit"] == int(error is not None), result
    assert result["github"] == github, result
    assert all(line.startswith("GET ") for line in result["reads"]), result
    assert not result["stdout"], result
    if error:
        assert result["stderr"].rstrip().splitlines()[-1].removeprefix("ValueError: ") == error, result
    else:
        assert not result["stderr"], result
