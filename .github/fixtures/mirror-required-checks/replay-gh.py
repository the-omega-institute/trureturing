#!/usr/bin/env python3
"""Replay the original GitHub responses in a local mirror worktree."""
from pathlib import Path
import json
import os
import sys

args = sys.argv[1:]
case = json.loads(Path(os.environ["MIRROR_REPLAY_CASE"]).read_text())
prefix = args[:2]
if prefix == ["auth", "status"]:
    sys.exit(0)
if prefix == ["repo", "view"]:
    print("mirror-fixture/local")
elif args[0] == "api":
    route = args[1]
    if "/branches/" in route:
        result = {"protected": True, "protection": {"required_status_checks": {"contexts": ["required"]}}}
    elif "/commits/" in route and route.endswith("/pulls"):
        result = [{"number": 33874}]
    elif route.endswith("/pulls/33874"):
        result = {"number":33874, "merged":True, "base":{"ref":"dev","repo":{"full_name":"mirror-fixture/local"}}, "merge_commit_sha":case["landing"]}
    else:
        sys.exit("unhandled API route " + route)
    print(json.dumps(result))
elif prefix == ["pr","list"]:
    print(json.dumps([{"number":33886, "state":"OPEN", "headRefOid":case["head"]}]))
elif prefix == ["pr","checks"]:
    if "--json" in args:
        print(json.dumps(case["checks"]))
        buckets = {row["bucket"] for row in case["checks"]}
        sys.exit(1 if buckets & {"fail","cancel"} else 8 if "pending" in buckets else 0)
elif prefix == ["run","list"]:
    print(json.dumps([{"databaseId":1,"headSha":case["head"],"event":"pull_request","status":"completed"}]))
elif prefix == ["pr","merge"]:
    assert args[2]=="33886" and args[args.index("--repo")+1]=="mirror-fixture/local"
    assert args[args.index("--match-head-commit")+1]==case["head"]
    marker=Path(case["marker"])
    marker.write_text("requested\n")
elif prefix == ["pr","view"]:
    assert Path(case["marker"]).is_file()
    print(json.dumps({"state":"MERGED", "mergedAt":"2026-11-24T16:05:00Z"}))
else:
    sys.exit("unexpected invocation "+str(args))
