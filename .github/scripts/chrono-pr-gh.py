#!/usr/bin/env python3
"""Run one GitHub command with the credential policy of the repository PR entry."""
import os
import shutil
import subprocess
import sys

args = sys.argv[1:]
env = os.environ.copy()
env.pop("GH_TOKEN", None)
create = args[:2] == ["pr", "create"]
if (create or env.get("GITHUB_TOKEN")) and (broker := shutil.which("gh-app")):
    # The outer chrono-pr process group and deadline bound the broker and GitHub.
    token = subprocess.run([broker, "token", "--auto"], capture_output=True)
    if token.returncode == 0 and token.stdout.strip():
        env["GH_TOKEN" if create else "GITHUB_TOKEN"] = token.stdout.decode().strip()
os.execvpe("gh", ["gh", *args], env)
