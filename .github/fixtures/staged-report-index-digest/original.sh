python3 - "$RUNNER_TEMP/module-index.json" >> "$GITHUB_OUTPUT" <<'PYTHON'
import json
import sys
from lean_generation_plan import digest

with open(sys.argv[1]) as index:
    print("sha256=" + digest(json.load(index)))
PYTHON
