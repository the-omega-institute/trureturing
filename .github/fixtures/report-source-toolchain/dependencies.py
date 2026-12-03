from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
def fetch(entry):
    path=Path(".lake/packages")/entry["name"]
    path.mkdir(parents=True, exist_ok=True)
    def git(*args):
        subprocess.run(["git","-C",str(path),*args], check=True)
    git("init","-q")
    git("remote","add","origin",entry["url"])
    git("fetch","--no-tags","--depth=1","origin",entry["rev"])
    git("checkout","-q","--detach","FETCH_HEAD")
entries=json.loads(Path("Reg/lake-manifest.json").read_text())["packages"]
with ThreadPoolExecutor(max_workers=3) as pool:
    list(pool.map(fetch,[entry for entry in entries if entry["type"]=="git"]))
