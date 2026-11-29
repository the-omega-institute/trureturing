"""Reject new direct imports of the vendored Omega libraries during extraction."""

import argparse
import base64
import json
import os
import re
import subprocess
import sys


ROOTS = {"OmegaMath", "OmegaMathlib", "OmegaInit", "OmegaBuild", "OmegaChecks"}
VENDORED = ("src/OmegaMath", "src/OmegaMathlib", "src/OmegaInit", "src/OmegaBuild",
            "src/OmegaChecks", "strict/OmegaInit", "strict/OmegaMathlib")
# Only the header is read. A document comment or a declaration ends it.
TOKEN = re.compile(r"\s+|--[^\n]*|/-(?![-!])|«[^»]*»|[^\s./«»-]+|.", re.DOTALL)
COMMENT = re.compile(r"/-|-/")


def tokens(source):
    pos = 0
    while pos < len(source):
        match = TOKEN.match(source, pos)
        word = match.group()
        pos = match.end()
        if word == "/-":
            depth = 1
            for delimiter in COMMENT.finditer(source, pos):
                depth += 1 if delimiter.group() == "/-" else -1
                if depth == 0:
                    pos = delimiter.end()
                    break
            else:
                return
        elif not word.isspace() and not word.startswith("--"):
            yield word


def omega_imports(source):
    words = iter(tokens(source))
    word = next(words, "")
    for prefix in ("module", "prelude"):
        if word == prefix:
            word = next(words, "")
    result = set()
    while word in {"public", "meta", "import"}:
        for modifier in ("public", "meta"):
            if word == modifier:
                word = next(words, "")
        if word != "import":
            break
        part = next(words, "")
        if part == "all":
            part = next(words, "")
        parts = [part.removeprefix("«").removesuffix("»")]
        word = next(words, "")
        while word == ".":
            parts.append(next(words, "").removeprefix("«").removesuffix("»"))
            word = next(words, "")
        if parts[0] in ROOTS:
            result.add(tuple(parts))
    return result


def git(*args):
    return subprocess.check_output(["git", *args])


def read_blob(oid):
    try:
        return git("cat-file", "blob", oid)
    except subprocess.CalledProcessError:
        repository = os.environ.get("GITHUB_REPOSITORY")
        if not repository:
            raise
    # Sparse Actions checkouts can omit blobs required by the comparison.
    sha = oid.decode("ascii")
    payload = json.loads(subprocess.check_output(
        ["gh", "api", f"repos/{repository}/git/blobs/{sha}"]))
    if payload["sha"] != sha or payload["encoding"] != "base64":
        raise ValueError(f"Unexpected response for Git blob {sha}")
    return base64.b64decode(payload["content"])


def additions(base, head):
    # Once the host sources are removed, imports resolve to the independent release.
    if not git("ls-tree", head, "--", *VENDORED):
        return
    fields = iter(git("diff", "--raw", "--no-abbrev", "--find-renames", "-z",
                      "--diff-filter=AMRT", base, head, "--", "*.lean").split(b"\0"))
    for header in fields:
        if not header:
            break
        old_mode, new_mode, old, new, status = header.split()
        path = next(fields)
        if status.startswith(b"R"):
            path = next(fields)
        if not new_mode.startswith(b"100"):
            continue

        def imports(oid):
            source = read_blob(oid)
            return omega_imports(source.decode("utf-8-sig")) if b"Omega" in source else set()

        after = imports(new)
        if after and old_mode.startswith(b":100"):
            after -= imports(old)
        for module in sorted(after):
            yield path.decode("utf-8", "backslashreplace"), ".".join(module)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base")
    parser.add_argument("head")
    args = parser.parse_args()
    failed = False
    for filename, name in additions(args.base, args.head):
        print(f"{filename}: 迁移期间禁止新增对旧 Omega 库的引用: {name}", file=sys.stderr)
        failed = True
    sys.exit(int(failed))
