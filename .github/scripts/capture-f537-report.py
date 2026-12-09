import hashlib, pathlib, re, sys, os
for line in sys.stdin:
    print(line, end="", flush=True)
    match = re.search(r"SCOPED_LEAN_REPORT path=(\S+) sha256=([0-9a-f]{64})", line)
    if match:
        data = pathlib.Path(match[1]).read_bytes()
        assert hashlib.sha256(data).hexdigest() == match[2]
        dst = pathlib.Path(os.environ["RUNNER_TEMP"]) / ("f537-report-" + match[2] + ".json")
        dst.write_bytes(data)
