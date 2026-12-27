"""Publish and verify a Truth mirror and advance Latest along protected dev history."""

import base64
from datetime import UTC, datetime
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tarfile
import tempfile
import zipfile

REPO = "the-omega-institute/trureturing"
URL = f"https://github.com/{REPO}"
REGISTRY = f"ghcr.io/{REPO}/truth-release"
MEDIA = "application/vnd.theomega.truth-release.bundle.v1"
WORKFLOW = ".github/workflows/truth-release-publish.yml"
RECORD = "truth-release-publication.v1.json"
TAG = r"truth-release-([0-9a-f]{64})"
PENDING = "<!-- truth-public-admission-pending -->"
OID = r"[0-9a-f]{40}"


def gh_read(*args):
    pin = Path(__file__).resolve().parents[1] / "actions/lean-cache-shards/pin-source.py"
    return runpy.run_path(str(pin))["gh_read"](*args)[0]


def history_query(repository, query, **variables):
    owner, name = repository.split("/")
    args = ["api", "graphql", "--include", "-f", "query=" + query, "-f", "owner=" + owner, "-f", "name=" + name]
    for key, value in variables.items():
        if value is not None:
            args.extend(["-f", f"{key}={value}"])
    response = json.loads(gh_read(*args))
    if response.get("errors"):
        raise ValueError(f"GitHub release history query failed: {response['errors']}")
    return response["data"]["repository"]


def release_digest(tag):
    match = re.fullmatch(TAG, tag)
    if not match:
        raise ValueError(f"invalid Truth release tag: {tag!r}")
    return "sha256:" + match[1]


def publication_source(tag, record):
    if (record["schema"] != "truth-release-publication.v1" or record["release_digest"] != release_digest(tag)
            or not re.fullmatch(OID, record["source_commit"])):
        raise ValueError(f"publication record disagrees with the release tag: {tag}")
    return record["source_commit"]


def api(path):
    return json.loads(gh_read("api", "--include", f"repos/{REPO}/{path}"))


def asset_digest(path):
    with path.open("rb") as stream:
        return "sha256:" + hashlib.file_digest(stream, "sha256").hexdigest()


def pin_document(pin, run, name, member, *, attempt=None):
    """Read a single small JSON member. Never extract or run Report artifacts."""
    query = "" if attempt else f"name={name}&"
    artifacts = [item for page in pin["api"](f"actions/runs/{run}/artifacts?{query}per_page=100", pages=True)
                 for item in page["artifacts"]]
    if attempt and not artifacts:
        # Only a failed attempt before the first upload can choose from the
        # original owner again. A lost pin must never rebind an existing run.
        jobs = [job for page in pin["api"](f"actions/runs/{run}/jobs?filter=all&per_page=100", pages=True)
                for job in page["jobs"] if job["run_attempt"] < attempt and job["name"] == "pin"]
        if (len(jobs) == attempt - 1 and {j["run_attempt"] for j in jobs} == set(range(1, attempt))
                and all(j["conclusion"] in ("failure", "cancelled") for j in jobs)
                and all([s["conclusion"] for s in j["steps"] if s["name"] == "Save Truth generations"]
                        == ["skipped"] for j in jobs)):
            return None
    matches = [item for item in artifacts if item["name"] == name]
    if (len(matches) != 1 or matches[0]["expired"] or matches[0]["workflow_run"]["id"] != run
            or matches[0]["workflow_run"]["head_branch"] != "dev"):
        raise ValueError(f"expected one live pin {name} from run {run}")
    artifact, = matches
    if not 0 < artifact["size_in_bytes"] <= 16384:
        raise ValueError("invalid pin size")
    identifier = pin["positive_id"](artifact["id"])
    data, _ = pin["gh_read"]("api", f"repos/{REPO}/actions/artifacts/{identifier}/zip")
    if len(data) != artifact["size_in_bytes"] or artifact["digest"] != "sha256:" + hashlib.sha256(data).hexdigest():
        raise ValueError("generation pin digest mismatch")
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        if archive.namelist() != [member] or archive.getinfo(member).file_size > 4096:
            raise ValueError("unexpected generation pin contents")
        value = json.loads(archive.read(member), object_pairs_hook=pin["unique_object"])
        if value is None:
            raise ValueError("empty generation pin")
        return value


def truth_history():
    program = Path(os.environ["RUNNER_TEMP"]) / "truth-target/release/truth-history"
    return json.loads(subprocess.check_output([program, "history"]))


def report_generations(pin, run):
    """The owner can complete backlog and current in one run. Drain old gaps first."""
    bound = set()
    for phase in ("backlog", "current"):
        selection = pin_document(pin, run, f"report-pin-{phase}-{run}", "selection.json")
        source = selection["source"]
        if source != "":
            if not isinstance(source, str) or not re.fullmatch(OID, source):
                raise ValueError("invalid Report source")
            bound.add(source)
    if not bound:
        return []

    records = truth_history()
    base = records[-1]["source_commit"]
    # A pending mirror still needs public admission. It can be selected
    # for verification but cannot supply predecessor rows or close a gap.
    published = {r["source_commit"] for r in records if not r["pending"]}
    history = pin["first_parents"](pin["protected_tip"]("dev"), base) + [base]
    for source in bound.difference(history):
        if compare(source, base) != "ahead":
            raise ValueError("Report source is outside protected dev first parents")
    # Never advance past the newest generation confirmed by this owner.
    start = next((i for i, source in enumerate(history) if source in bound), None)
    if start is None:
        return []
    # A mirror can be public when the subsequent promotion fails. Recover
    # the most recent source, even if a late older release was created last.
    mirrored = {r["source_commit"] for r in records}
    newest = next(source for source in history if source in mirrored)
    latest = api("releases/latest")["tag_name"]
    if newest in history[start:] and not any(
            r["source_commit"] == newest and r["tagName"] == latest for r in records):
        # A recovery consumes the same confirmed index as a new publication.
        bound, history, start = {newest}, [newest], 0
        published.discard(newest)
    refs = pin["publication_refs"]("report")
    marker = pin["marker_source"]("report")
    selected = []
    for source in reversed(history[start:]):
        if source in published:
            continue
        if source not in refs:
            if source in bound:
                raise ValueError("missing confirmed Report tag")
            continue
        tag = f"lean-modules-{source}-report"
        assets = pin["exact_release"](tag, source, refs[source])
        if pin["index_status"]("report", source, assets, marker) == "published":
            selected.append({"source": source, "index": assets["index.json"]["digest"]})
            if len(selected) == 2:
                break
        elif source in bound:
            raise ValueError("missing confirmed Report index")
    return selected


def generations():
    pin = runpy.run_path(str(Path(__file__).resolve().parents[1] / "actions/lean-cache-shards/pin-source.py"))
    run = pin["positive_id"](int(os.environ["GITHUB_RUN_ID"]))
    attempt = pin["positive_id"](int(os.environ["GITHUB_RUN_ATTEMPT"]))
    selected = (pin_document(pin, run, f"generation-pin-{run}", "sources.json", attempt=attempt)
                if attempt > 1 else None)
    upload = selected is None
    if not upload:
        if (not isinstance(selected, list) or len(selected) > 2
                or any(not isinstance(row, dict) or set(row) != {"source", "index"}
                       or not isinstance(row["source"], str) or not re.fullmatch(OID, row["source"])
                       or not isinstance(row["index"], str) or not re.fullmatch(r"sha256:[0-9a-f]{64}", row["index"])
                       for row in selected)
                or len({row["source"] for row in selected}) != len(selected)):
            raise ValueError("invalid pinned Truth generations")
        for row in selected:
            if pin["publication_status"]("report", row["source"]) != "published":
                raise ValueError("pinned Report is no longer published")
    else:
        selected = report_generations(pin, pin["positive_id"](int(os.environ["REPORT_RUN"])))
        directory = Path(os.environ["RUNNER_TEMP"]) / "pin"
        directory.mkdir()
        (directory / "sources.json").write_text(json.dumps(selected) + "\n")
    print(f"Truth generations in publication order: {selected}", flush=True)
    with open(os.environ["GITHUB_OUTPUT"], "a") as output:
        for key, row in (("source", selected[-1] if selected else {}),
                         ("older", selected[0] if len(selected) == 2 else {})):
            print(key + "=" + row.get("source", ""), file=output)
            print(key + "_index=" + row.get("index", ""), file=output)
        print("upload=" + str(upload).lower(), file=output)


def release_for_publish(tag):
    query = """
      query($owner: String!, $name: String!, $tag: String!) {
        repository(owner: $owner, name: $name) {
          nameWithOwner
          release(tagName: $tag) { databaseId }
        }
      }"""
    repository = history_query(REPO, query, tag=tag)
    if repository is None or repository["nameWithOwner"] != REPO:
        raise ValueError("cannot confirm the Truth release repository")
    # The protected publish job grants contents: write, so this lookup can see drafts.
    match = repository["release"]
    if match is None:
        return None
    release_id = match["databaseId"]
    if type(release_id) is not int or release_id < 1:
        raise ValueError(f"invalid release ID for {tag}")
    # REST exposes asset state, including starter assets left by failed uploads.
    release = api(f"releases/{release_id}")
    if release["id"] != release_id or release["tag_name"] != tag or type(release["draft"]) is not bool:
        raise ValueError(f"unexpected release metadata for {tag}")
    return release


def publish(assets, reference):
    record = json.loads((assets / RECORD).read_bytes())
    tag = "truth-release-" + record["release_digest"].removeprefix("sha256:")
    source = publication_source(tag, record)
    if not re.fullmatch(re.escape(REGISTRY) + r"@sha256:[a-f0-9]{64}", reference):
        raise ValueError("invalid Truth OCI reference")
    release = release_for_publish(tag)
    # The promotion PATCH clears this recovery hint after public admission.
    # It never supplies a source, producer, signature or artifact identity.
    notes = f"Truth bundle for {source}. OCI: {reference}.\n\n{PENDING}"
    if release is None:
        # GitHub creates the distribution tag on the default branch.
        subprocess.run(["gh", "release", "create", tag, "--repo", REPO, "--draft",
                        "--title", f"Truth release {tag.removeprefix('truth-release-')}",
                        "--notes", notes], check=True)
        existing = {}
    else:
        if not release["draft"]:
            return
        existing = {asset["name"]: asset for asset in release["assets"]}
        if len(existing) != len(release["assets"]):
            raise ValueError(f"duplicate asset names on draft {tag}")

    pending = []
    starters = []
    for name in (tag + ".tar.gz", RECORD):
        asset = existing.get(name)
        if asset and asset["state"] == "starter":
            starters.append(name)
        elif asset:
            if asset["state"] != "uploaded" or asset["digest"] != asset_digest(assets / name):
                raise ValueError(f"conflicting asset on draft {tag}: {name}")
            continue
        pending.append(assets / name)
    for name in starters:
        subprocess.run(["gh", "release", "delete-asset", tag, name, "--repo", REPO, "--yes"], check=True)
    if pending:
        subprocess.run(["gh", "release", "upload", tag, *pending, "--repo", REPO], check=True)
    # Resumed drafts may still have a historical target saved by an earlier publisher.
    subprocess.run(["gh", "release", "edit", tag, "--repo", REPO, "--target", "dev",
                    "--notes", notes, "--draft=false", "--latest=false"], check=True)


def require_stable(release):
    tag = release["tag_name"]
    release_digest(tag)
    if release["draft"] or release["prerelease"] or not release["published_at"]:
        raise ValueError(f"{tag} is not a published stable mirror")


def fetch_asset(release, name, assets):
    matches = [asset for asset in release["assets"] if asset["name"] == name]
    if len(matches) != 1 or matches[0]["state"] != "uploaded":
        raise ValueError(f"missing public asset {name}")
    asset = matches[0]
    url = f"{URL}/releases/download/{release['tag_name']}/{name}"
    path = assets / name
    options = ["--fail", "--silent", "--show-error", "--location", "--retry", "3",
               "--proto", "=https", "--output", path, url]
    try:
        subprocess.run(["curl", *options], check=True)
    except subprocess.CalledProcessError as error:
        if error.returncode != 92:  # CURLE_HTTP2_STREAM
            raise
        subprocess.run(["curl", "--http1.1", *options], check=True)
    digest = asset_digest(path)
    if digest != asset["digest"] or path.stat().st_size != asset["size"]:
        raise ValueError(f"public asset differs from its release digest or size: {name}")
    return digest


def read_coordinate(release, assets):
    require_stable(release)
    fetch_asset(release, RECORD, assets)
    record = json.loads((assets / RECORD).read_bytes())
    publication_source(release["tag_name"], record)
    return record


def can_restore_latest(tag, source):
    """Only the newest verified mirror since the cutover may reclaim Latest."""
    found = False
    for release in truth_history():
        if release["tagName"] == tag:
            if release["source_commit"] != source:
                raise ValueError("verified source changed during Latest recovery")
            found = True
            continue
        other = release["source_commit"]
        if other == source:
            if not found:
                return False
            continue
        status = compare(other, source)
        if status == "behind":
            return False
        if status != "ahead":
            raise ValueError("public Truth releases have incomparable histories")
    if not found:
        raise ValueError("verified candidate is missing from public Truth history")
    return True


def contents(path, revision):
    return base64.b64decode(api(f"contents/{path}?ref={revision}")["content"])


def producer_at(revision):
    if not re.fullmatch(OID, revision):
        raise ValueError("invalid certified workflow revision")
    # Accept only the literal producer selected by the certified workflow.
    workflow = contents(WORKFLOW, revision).decode()
    if 'ref: ${{ env.TRUTH_TOOLS_COMMIT }}' in workflow:
        match = re.search(r"^  TRUTH_TOOLS_COMMIT: (" + OID + ")$", workflow, re.MULTILINE)
        if not match:
            raise ValueError("invalid literal Truth producer pin")
        return match[1]
    raise ValueError("unrecognized producer selection in the signing workflow")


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
    release_digest(tag)
    release = api("releases/tags/" + tag)
    if release["tag_name"] != tag:
        raise ValueError("received another release")
    record = read_coordinate(release, assets)
    source = record["source_commit"]
    if source != pinned_source:
        raise ValueError("mirror differs from the pinned source")
    tree = api(f"git/commits/{source}")["tree"]["sha"]
    if record["source_tree"] != tree:
        raise ValueError("record does not identify the source commit's tree")
    archive = assets / (tag + ".tar.gz")
    archive_digest = fetch_asset(release, archive.name, assets)
    reference, producer = attest(tag, release["body"], archive_digest, archive.stat().st_size, record)
    # Bind the record used for promotion to the same layer as the public archive.
    return dict(tag=tag, source=source, producer=producer, reference=reference,
                record_sha256=record_digest(archive, (assets / RECORD).read_bytes()))


def record_digest(archive, expected):
    found = False
    with tarfile.open(archive, "r|gz") as bundle:
        for item in bundle:
            if item.name.removeprefix("./") != RECORD:
                continue
            if found or not item.isfile() or item.size != len(expected):
                raise ValueError("invalid publication record in the attested archive")
            if bundle.extractfile(item).read() != expected:
                raise ValueError("public record differs from the attested archive")
            found = True
    if not found:
        raise ValueError("missing publication record in the attested archive")
    return hashlib.sha256(expected).hexdigest()


def compare(base, head):
    if base == head:
        return "identical"
    return api(f"compare/{base}...{head}?per_page=1")["status"]


def presentation(tag, published, source, reference):
    stamp = datetime.fromisoformat(published).astimezone(UTC)
    base = f"{URL}/releases/download/{tag}"
    lean = f"{URL}/releases/tag/lean-modules-{source}"
    return {
        "name": f"Truth · {stamp:%Y-%m-%d} · {source[:8]}",
        "body": (f"Published {stamp:%Y-%m-%d %H:%M} UTC.\n\n"
                 f"[Download Truth bundle]({base}/{tag}.tar.gz) · "
                 f"[Publication record]({base}/{RECORD})\n\n"
                 f"For the same source, see the [Lean compiler cache]({lean}) and [module report]({lean}-report).\n\n"
                 f"OCI manifest `{reference}`"),
    }


def promote(tag, source, reference, assets):
    release_digest(tag)
    candidate = api("releases/tags/" + tag)
    require_stable(candidate)
    if candidate["tag_name"] != tag or publication_source(tag, json.loads((assets / RECORD).read_bytes())) != source:
        raise ValueError("verified release source changed before promotion")
    for name in (RECORD, tag + ".tar.gz"):
        digest = asset_digest(assets / name)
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
            current = read_coordinate(latest, Path(directory))
        archive, = [asset for asset in latest["assets"] if asset["name"] == latest["tag_name"] + ".tar.gz"
                    and asset["state"] == "uploaded"]
        attest(latest["tag_name"], latest["body"], archive["digest"], archive["size"], current)
        relation = compare(current["source_commit"], source)
    if relation not in ("ahead", "identical", "behind"):
        raise ValueError("Latest and candidate have incomparable histories")
    page = presentation(tag, candidate["published_at"], source, reference)
    if relation == "ahead":
        page["make_latest"] = "true"
    elif all(candidate[key] == value for key, value in page.items()):
        return
    elif latest["id"] != candidate["id"]:
        page["make_latest"] = "false"
    # Do not reuse a legacy target when updating release metadata. Existing tags stay put.
    command = [
        "gh", "api", f"repos/{REPO}/releases/{candidate['id']}", "--method", "PATCH", "-f", "target_commitish=dev",
    ]
    for key, value in page.items():
        command.extend(["-f", f"{key}={value}"])
    # Execute the PATCH once, independently of the retryable Latest readback.
    json.loads(subprocess.check_output(command))
    expected = tag if relation == "ahead" else latest["tag_name"]
    if api("releases/latest")["tag_name"] != expected:
        raise ValueError("Latest differs from the expected release after updating the mirror")


if __name__ == "__main__":
    assets = Path(os.environ["RUNNER_TEMP"]) / "truth-public-mirror"
    if sys.argv[1] == "publish":
        publish(Path(os.environ["RUNNER_TEMP"]) / "truth-assets", os.environ["REFERENCE"])
    elif sys.argv[1] == "generations":
        generations()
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
        raise ValueError("expected publish, generations, verify or promote")
