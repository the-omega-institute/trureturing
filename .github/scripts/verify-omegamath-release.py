"""Run the host's pinned OmegaMath release verifier from its checkout root."""
import os
from pathlib import Path
import sys


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[2]
    pins = root / "Meta/omegamath-verifier"
    os.environ["MISE_ACTIVATE_AGGRESSIVE"] = "1"
    os.execvp("mise", [
        "mise", "-C", str(pins), "exec", "http:trureturing-omega-release", "http:chrono-distribution",
        "--", "/usr/bin/env", "-C", str(root), "trureturing-omega-release", *sys.argv[1:],
    ])
