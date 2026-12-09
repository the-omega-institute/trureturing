import hashlib, pathlib, re, sys, os, shutil
for line in sys.stdin:
    print(line, end="", flush=True)
    match = re.search(r"SCOPED_LEAN_REPORT path=(\S+) sha256=([0-9a-f]{64})", line)
    if match:
        data = pathlib.Path(match[1]).read_bytes()
        assert hashlib.sha256(data).hexdigest() == match[2]
        bundle = pathlib.Path(os.environ["RUNNER_TEMP"]) / "f537-report"
        bundle.mkdir(exist_ok=True)
        src = pathlib.Path(match[1])
        for suffix in ("", ".materials.zip", ".sha256", ".input.attestation", ".provenance.json"):
            part = pathlib.Path(str(src) + suffix)
            if part.is_file():
                shutil.copyfile(part, bundle / ("scoped.json" + suffix))
        assert (bundle / "scoped.json.materials.zip").is_file()
