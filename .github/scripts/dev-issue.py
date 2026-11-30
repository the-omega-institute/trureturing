"""Verify the planning issue for a pull request against GitHub's current data."""

import argparse
import hashlib
import json
import re
import subprocess
import sys

FIELDS = ("problem", "plan", "diagram", "acceptance")
FIELD = re.compile(r"^##[ \t]+\S.*?[ \t]+<!-- dev-issue:(problem|plan|diagram|acceptance) -->[ \t]*$")
FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
REFERENCE = re.compile(r"^(?:Refs|Closes)[ \t]+#([1-9][0-9]*)[ \t]*$", re.IGNORECASE)


def blocks(body):
    """Yield visible top-level lines, marked headings and complete fenced blocks."""
    fence = ""
    code = []
    comment = False
    for line in body.splitlines():
        boundary = FENCE.match(line)
        if fence:
            if boundary and boundary[1].startswith(fence) and not boundary[2].strip():
                yield "code", "\n".join(code)
                fence = ""
            else:
                code.append(line)
            continue
        if not comment:
            field = FIELD.fullmatch(line)
            if field:
                yield "field", field[1]
                continue
            if boundary:
                fence = boundary[1]
                code = []
                continue
        # Template guidance and commented-out references do not supply evidence.
        visible = ""
        while line:
            if comment:
                _, end, line = line.partition("-->")
                comment = not bool(end)
            else:
                prefix, start, line = line.partition("<!--")
                visible += prefix
                comment = bool(start)
        yield "text", visible


def validate_body(body):
    sections = {}
    current = None
    for kind, value in blocks(body):
        if kind == "field":
            if value in sections:
                raise ValueError(f"Duplicate issue section: {value}")
            current = value
            sections[current] = []
        elif kind == "text" and re.match(r"^#{1,2}(?:\s|$)", value):
            current = None
        elif current:
            sections[current].append((kind, value))

    for field in FIELDS:
        entries = sections.get(field, [])
        if field == "diagram":
            if not any(kind == "code" and re.search(r"->|<-|=>|--|\||\+-", value)
                       and any(c.isalnum() for c in value) for kind, value in entries):
                raise ValueError("Add a fenced architecture diagram with ASCII connectors under diagram.")
        elif not any(kind == "text" and any(c.isalnum() for c in value)
                     for kind, value in entries):
            raise ValueError(f"Fill in the {field} section using the dev change issue template.")


def verify(repository, number, head, fetch):
    pr = fetch(f"repos/{repository}/pulls/{number}")
    if pr["head"]["sha"] != head:
        raise ValueError("PR head changed. Use the check on the current head.")
    references = {int(match[1]) for kind, value in blocks(pr["body"] or "")
                  if kind == "text" and (match := REFERENCE.fullmatch(value))}
    if not references:
        raise ValueError("Put Refs #123 or Closes #123 on its own line for the local planning issue.")
    for reference in sorted(references):
        issue = fetch(f"repos/{repository}/issues/{reference}")
        if ("pull_request" in issue or issue["number"] != reference or
                issue["repository_url"] != pr["base"]["repo"]["url"]):
            raise ValueError(f"#{reference} must identify an issue in the base repository.")
        if issue["created_at"] > pr["created_at"] or reference >= number:
            raise ValueError(f"#{reference} must already exist when the PR is opened.")
        body = issue["body"] or ""
        try:
            validate_body(body)
        except ValueError as error:
            raise ValueError(f"#{reference}: {error}") from error
        digest = hashlib.sha256(body.encode()).hexdigest()
        print(f"PR #{number} at {head}: issue #{reference}, body SHA-256 {digest}")


def fetch_api(endpoint):
    result = subprocess.run(["gh", "api", endpoint], check=True, stdout=subprocess.PIPE)
    return json.loads(result.stdout)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository")
    parser.add_argument("number", type=int)
    parser.add_argument("head")
    args = parser.parse_args()
    try:
        verify(args.repository, args.number, args.head, fetch_api)
    except (ValueError, KeyError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
