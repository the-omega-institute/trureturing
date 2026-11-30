"""Run the host's pinned OmegaMath release verifier from its checkout root."""
import os
from pathlib import Path
import sys


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[2]
    os.chdir(root)
    os.environ["MISE_CONFIG_FILE"] = str(root / "Meta/omegamath-verifier/mise.toml")
    os.execvp("mise", ["mise", "exec", "http:trureturing-omega-release", "http:chrono-distribution",
                       "--", "trureturing-omega-release", *sys.argv[1:]])
