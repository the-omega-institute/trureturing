"""Publish a verified Scribe pack and add reader navigation to its public page."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def publish(options):
    env = os.environ.copy()
    prefix = env["PREFIX"]
    verification = options[0] == "--verification-branch"
    with tempfile.NamedTemporaryFile() as local_output:
        if not verification and not env.get("GITHUB_OUTPUT"):
            env["GITHUB_OUTPUT"] = local_output.name
        subprocess.run(["trureturing-scribe-publish", "--prefix", prefix, *options], check=True, env=env)
        lines = Path(env["GITHUB_OUTPUT"]).read_text().splitlines()
        receipt = re.fullmatch(r"digest=([0-9a-f]{64})", lines[-1] if lines else "")
        if not receipt:
            raise ValueError("Scribe publication did not output its verified digest")
        digest = receipt[1]

    repository = env.get("SCRIBE_RELEASE_REPO") or env.get("GITHUB_REPOSITORY") or "the-omega-institute/trureturing"
    tag = f"{prefix}-{digest}"
    endpoint = f"repos/{repository}/releases"
    release = json.loads(subprocess.check_output(["gh", "api", f"{endpoint}/tags/{tag}"]))
    if release["tag_name"] != tag or release["draft"] is not False:
        raise ValueError(f"Expected a public Scribe release for {tag}")

    label = "verification pack" if verification else "resource pack"
    description = "This pack verifies Scribe publication and download." if verification else "This pack contains verified Scribe resources."
    title = f"Scribe {label} · {digest[:8]}"
    intro = f"{description} [Download the latest Truth snapshot and DAG](https://github.com/{repository}/releases/latest)."
    body = release["body"] or ""
    if intro not in body.splitlines():
        body = intro + ("\n\n" + body if body else "")
    if title != release["name"] or body != release["body"]:
        subprocess.run(
            ["gh", "api", "--method", "PATCH", f"{endpoint}/{release['id']}", "--input", "-", "--silent"],
            input=json.dumps({"name": title, "body": body, "make_latest": "false"}).encode(),
            check=True,
        )


if __name__ == "__main__":
    try:
        publish(sys.argv[1:])
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
