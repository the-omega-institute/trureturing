#!/usr/bin/env python3
"""Fixture subprocess for the Release reads used by the packaged sparse commands."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import sys


def main(args):
    store = Path(os.environ["SPARSE_FIXTURE_RELEASES"])
    assets = sorted(store.glob("*/*"))
    if args[:2] == ["api", "--include"]:
        source = assets[int(args[-1].rsplit("/", 1)[1]) - 1]
        field = next(arg for arg in args if arg.startswith("Range: bytes="))
        bounds = field.removeprefix("Range: bytes=")
        start, end = map(int, bounds.split("-"))
        data = source.read_bytes()
        assert 0 <= start <= end < len(data)
        sys.stdout.buffer.write(
            f"HTTP/2 206 Partial Content\r\nContent-Range: bytes {bounds}/{len(data)}\r\n\r\n".encode()
        )
        sys.stdout.buffer.write(data[start:end + 1])
    elif args[:2] == ["release", "download"]:
        destination = Path(args[args.index("--dir") + 1])
        name = args[args.index("--pattern") + 1]
        shutil.copyfile(store / args[2] / name, destination / name)
    elif args[0] == "api" and "/releases/tags/" in args[1]:
        tag = args[1].rsplit("/", 1)[1]
        matches = [
            {"name": item.name, "id": index, "size": item.stat().st_size,
             "digest": "sha256:" + hashlib.sha256(item.read_bytes()).hexdigest()}
            for index, item in enumerate(assets, 1) if item.parent.name == tag
        ]
        print(json.dumps({"tag_name": tag, "draft": False, "assets": matches} if matches
                         else {"status": "404"}))
        return 0 if matches else 1
    elif args[0] == "api":
        replies = json.loads(Path(os.environ["SPARSE_FIXTURE_API"]).read_bytes())
        print(json.dumps(replies[args[1]]))
    else:
        raise ValueError(f"unexpected fixture command {args!r}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
