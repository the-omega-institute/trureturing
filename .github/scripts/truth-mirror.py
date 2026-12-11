"""Verify a public Truth mirror and advance Latest along protected dev history."""

import base64
from datetime import UTC, datetime
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tarfile
import tempfile

REPO = "the-omega-institute/trureturing"
URL = f"https://github.com/{REPO}"
REGISTRY = f"ghcr.io/{REPO}/truth-release"
MEDIA = "application/vnd.theomega.truth-release.bundle.v1"
WORKFLOW = ".github/workflows/truth-release-publish.yml"
RECORD = "truth-release-publication.v1.json"
TAG = r"truth-release-([a-f0-9]{64})"
OID = r"[a-f0-9]{40}"


def api(path, *options):
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{REPO}/{path}", *options]))


def release_digest(tag):
    match = re.fullmatch(TAG, tag)
    if not match:
        raise ValueError(f"invalid Truth release tag: {tag!r}")
    return "sha256:" + match[1]


def public_source(release):
    tag = release["tag_name"]
    release_digest(tag)
    if release["draft"] or release["prerelease"] or not release["published_at"]:
        raise ValueError(f"{tag} is not a published stable mirror")
    obj = api(f"git/ref/tags/{tag}")["object"]
    if obj["type"] == "tag" and re.fullmatch(OID, obj["sha"]):
        obj = api(f"git/tags/{obj['sha']}")["object"]
    if obj["type"] != "commit" or not re.fullmatch(OID, obj["sha"]):
        raise ValueError(f"{tag} must resolve to a commit")
    return obj["sha"]


def fetch_asset(release, name, assets):
    matches = [asset for asset in release["assets"] if asset["name"] == name]
    if len(matches) != 1 or matches[0]["state"] != "uploaded":
        raise ValueError(f"missing public asset {name}")
    asset = matches[0]
    url = f"{URL}/releases/download/{release['tag_name']}/{name}"
    path = assets / name
    subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location", "--retry", "3",
                    "--proto", "=https", "--output", path, url], check=True)
    with path.open("rb") as stream:
        digest = "sha256:" + hashlib.file_digest(stream, "sha256").hexdigest()
    if digest != asset["digest"] or path.stat().st_size != asset["size"]:
        raise ValueError(f"public asset differs from its release digest or size: {name}")
    return digest


def read_coordinate(release, assets):
    source = public_source(release)
    fetch_asset(release, RECORD, assets)
    record = json.loads((assets / RECORD).read_bytes())
    if (record["source_commit"] != source or record["schema"] != "truth-release-publication.v1"
            or record["release_digest"] != release_digest(release["tag_name"])):
        raise ValueError("publication record disagrees with the release tag")
    return record


def can_restore_latest(tag, source):
    """Only a verified mirror covering every public Truth source may reclaim Latest."""
    reader = runpy.run_path(str(Path(__file__).with_name("read-module-reports.py")))
    releases = reader["published_truth_releases"](REPO)
    same_source = [r for r in releases if r["tagCommit"]["oid"] == source]
    if not any(r["tagName"] == tag for r in same_source):
        raise ValueError("verified candidate is missing from public Truth history")
    if same_source[0]["tagName"] != tag:
        return False

    others = [r for r in releases if r["tagCommit"]["oid"] != source]
    owner, repo = REPO.split("/")
    for offset in range(0, len(others), 20):
        batch = others[offset:offset + 20]
        # Tag names already match the reader's strict digest pattern.
        fields = [f'r{i}:release(tagName:"{r["tagName"]}")'
                  '{tagCommit{oid} tag{compare(headRef:$source){status}}}' for i, r in enumerate(batch)]
        query = ("query($owner:String!,$repo:String!,$source:String!){repository(owner:$owner,name:$repo){"
                 + " ".join(fields) + "}}")
        response = json.loads(subprocess.check_output([
            "gh", "api", "graphql", "-f", "query=" + query, "-f", "owner=" + owner,
            "-f", "repo=" + repo, "-f", "source=" + source,
        ]))["data"]["repository"]
        for i, release in enumerate(batch):
            row = response[f"r{i}"]
            if row["tagCommit"]["oid"] != release["tagCommit"]["oid"]:
                raise ValueError("Truth tag changed during comparison")
            status = row["tag"]["compare"]["status"]
            if status == "BEHIND":
                return False
            if status != "AHEAD":
                raise ValueError("public Truth releases have incomparable histories")
    return True


def contents(path, revision):
    return base64.b64decode(api(f"contents/{path}?ref={revision}")["content"])


def producer_at(revision):
    if not re.fullmatch(OID, revision):
        raise ValueError("invalid certified workflow revision")
    # Read the signer's pin as data, including workflows predating the tools release pin.
    workflow = contents(WORKFLOW, revision).decode()
    if 'ref: ${{ env.TRUTH_TOOLS_COMMIT }}' in workflow:
        match = re.search(r"^  TRUTH_TOOLS_COMMIT: (" + OID + ")$", workflow, re.MULTILINE)
        if not match:
            raise ValueError("invalid literal Truth producer pin")
        return match[1]
    if 'ref: ${{ needs.pin.outputs.producer }}' not in workflow or "install-tools.py --print-source" not in workflow:
        raise ValueError("unrecognized producer selection in the signing workflow")
    installer = runpy.run_path(str(Path(__file__).with_name("install-tools.py")))
    pin = installer["parse_pin"](contents("Meta/tools-release.json", revision))
    return pin.get("source_sha") or installer["verify_adopted_source"](pin)


def attest(tag, body, archive_digest, size, record):
    digest = release_digest(tag)
    references = set(re.findall(re.escape(REGISTRY) + r"@(sha256:[a-f0-9]{64})(?![a-f0-9])", body))
    if len(references) != 1:
        raise ValueError("mirror must name its immutable GHCR manifest")
    manifest_digest, = references
    reference = f"{REGISTRY}@{manifest_digest}"
    raw = subprocess.check_output(["oras", "manifest", "fetch", "--output", "-", reference])
    if "sha256:" + hashlib.sha256(raw).hexdigest() != manifest_digest:
        raise ValueError("GHCR manifest bytes differ from the mirror reference")
    verified = json.loads(subprocess.check_output([
        "gh", "attestation", "verify", "oci://" + reference, "--repo", REPO, "--source-ref", "refs/heads/dev",
        "--cert-identity", f"{URL}/{WORKFLOW}@refs/heads/dev", "--format", "json",
    ]))
    manifest = json.loads(raw)
    layer, = manifest["layers"]
    annotations = manifest["annotations"]
    if (manifest["artifactType"] != MEDIA or layer["mediaType"] != MEDIA + "+tar+gzip"
            or layer["digest"] != archive_digest or layer["size"] != size
            or layer["annotations"]["org.opencontainers.image.title"] != tag + ".tar.gz"
            or annotations["org.theomega.truth-release.release-digest"] != digest
            or annotations["org.opencontainers.image.revision"] != record["source_commit"]
            or annotations["org.opencontainers.image.source"] != f"{URL}/commit/{record['source_commit']}"):
        raise ValueError("attested OCI manifest differs from the public archive or source")
    for entry in verified:
        result = entry["verificationResult"]
        expected_subject = {"name": REGISTRY, "digest": {"sha256": manifest_digest[7:]}}
        if expected_subject in result["statement"]["subject"]:
            producer = producer_at(result["signature"]["certificate"]["buildSignerDigest"])
            if producer == record["producer_commit"]:
                return reference, producer
    raise ValueError("no verified Truth workflow attestation matches the mirror's producer and OCI subject")


def verify(tag, pinned_source, assets):
    digest = release_digest(tag)
    release = api("releases/tags/" + tag)
    if release["tag_name"] != tag:
        raise ValueError("received another release")
    record = read_coordinate(release, assets)
    source = record["source_commit"]
    if not re.fullmatch(OID, pinned_source) or compare(pinned_source, source) not in ("ahead", "identical"):
        raise ValueError("mirror does not cover the pinned source")
    tree = api(f"git/commits/{source}")["tree"]["sha"]
    if record["source_tree"] != tree:
        raise ValueError("record does not identify the tagged source tree")
    archive = assets / (tag + ".tar.gz")
    archive_digest = fetch_asset(release, archive.name, assets)
    dag_digest = fetch_asset(release, "DAG.md", assets)
    reference, producer = attest(tag, release["body"], archive_digest, archive.stat().st_size, record)
    # The offline verifier checks this snapshot as part of the complete release.
    with tarfile.open(archive, "r|gz") as bundle:
        for item in bundle:
            if item.name.removeprefix("./") == "source-snapshot.v1.json" and item.isfile():
                snapshot = json.load(bundle.extractfile(item))
                break
        else:
            raise ValueError("missing source snapshot")
    if snapshot["dag_md_sha256"] != dag_digest:
        raise ValueError("public DAG differs from the attested source snapshot")
    return dict(tag=tag, digest=digest, source=source, producer=producer, reference=reference)


def compare(base, head):
    if base == head:
        return "identical"
    return api(f"compare/{base}...{head}?per_page=1")["status"]


def presentation(tag, published, source, reference):
    stamp = datetime.fromisoformat(published).astimezone(UTC)
    base = f"{URL}/releases/download/{tag}"
    lean = f"{URL}/releases/tag/lean-modules-{source}"
    return {
        "name": f"Truth and DAG · {stamp:%Y-%m-%d} · {source[:8]}",
        "body": (f"Published {stamp:%Y-%m-%d %H:%M} UTC.\n\n"
                 f"[View DAG.md]({base}/DAG.md) · [Download Truth bundle]({base}/{tag}.tar.gz) · "
                 f"[Publication record]({base}/{RECORD})\n\n"
                 f"For the same source, see the [Lean compiler cache]({lean}) and [module report]({lean}-report).\n\n"
                 f"OCI manifest `{reference}`"),
    }


def promote(tag, source, reference, assets):
    release_digest(tag)
    candidate = api("releases/tags/" + tag)
    if candidate["tag_name"] != tag or public_source(candidate) != source:
        raise ValueError("verified release tag changed before promotion")
    for name in (RECORD, "DAG.md", tag + ".tar.gz"):
        with (assets / name).open("rb") as stream:
            digest = "sha256:" + hashlib.file_digest(stream, "sha256").hexdigest()
        if not any(row["name"] == name and row["state"] == "uploaded" and row["digest"] == digest
                   for row in candidate["assets"]):
            raise ValueError(f"verified release asset changed before promotion: {name}")
    if compare(source, "dev") not in ("ahead", "identical"):
        raise ValueError("candidate source is outside dev")
    latest = api("releases/latest")
    if latest["id"] == candidate["id"] and latest["tag_name"] == tag:
        relation = "identical"
    elif not re.fullmatch(TAG, latest["tag_name"]):
        if not can_restore_latest(tag, source):
            raise ValueError("recover Latest using the newer public Truth mirror")
        relation = "ahead"
    else:
        with tempfile.TemporaryDirectory() as directory:
            current = read_coordinate(latest, Path(directory))["source_commit"]
        relation = compare(current, source)
    if relation not in ("ahead", "identical", "behind"):
        raise ValueError("Latest and candidate have incomparable histories")
    page = presentation(tag, candidate["published_at"], source, reference)
    if relation == "ahead":
        page["make_latest"] = "true"
    elif all(candidate[key] == value for key, value in page.items()):
        return
    elif latest["id"] != candidate["id"]:
        page["make_latest"] = "false"
    api(f"releases/{candidate['id']}", "--method", "PATCH",
        *(arg for key, val in page.items() for arg in ("-f", f"{key}={val}")))
    expected = tag if relation == "ahead" else latest["tag_name"]
    if api("releases/latest")["tag_name"] != expected:
        raise ValueError("Latest differs from the expected release after updating the mirror")


if __name__ == "__main__":
    assets = Path(os.environ["RUNNER_TEMP"]) / "truth-public-mirror"
    if sys.argv[1] == "pin":
        tag = os.environ["MIRROR_TAG"]
        release_digest(tag)
        release = api("releases/tags/" + tag)
        if release["tag_name"] != tag:
            raise ValueError("received another release")
        source = public_source(release)
        if compare(source, "dev") not in ("ahead", "identical"):
            raise ValueError("mirror source is outside dev")
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            print("source=" + source, file=output)
    elif sys.argv[1] == "verify":
        assets.mkdir()
        tag = os.environ["MIRROR_TAG"]
        if not tag:
            record = Path(os.environ["RUNNER_TEMP"]) / "truth-assets" / RECORD
            tag = "truth-release-" + json.loads(record.read_bytes())["release_digest"].removeprefix("sha256:")
        values = verify(tag, os.environ["PINNED_SOURCE"], assets)
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            for key, value in values.items():
                print(f"{key}={value}", file=output)
    elif sys.argv[1] == "promote":
        promote(os.environ["MIRROR_TAG"], os.environ["SOURCE"], os.environ["REFERENCE"], assets)
    else:
        raise ValueError("expected pin, verify or promote")
