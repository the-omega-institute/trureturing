#!/usr/bin/env python3
import json
import os
from pathlib import Path
import sys

args = sys.argv[1:]
if args[:2] != ["issue", "list"]:
    os.execv(os.environ["SYSTEM_GH"], [os.environ["SYSTEM_GH"], *args])
assert args[:5] == ["issue", "list", "--state", "open", "--search"]
assert args[6:11] == ["--limit", "500", "--json", "number,title", "--jq"] and len(args) == 12
query, where = args[5].split()
assert query in ("Preregister", "preregistration") and where == "in:title"
for item in json.loads((Path(os.environ["BRIEF_QUERIES"]) / (query + ".json")).read_bytes()):
    print(f"#{item['number']} {item['title']}")
