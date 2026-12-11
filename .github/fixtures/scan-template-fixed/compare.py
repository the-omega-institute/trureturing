"""Compare the issued command with the exact preflight used in theory scan 83."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

binary, predecessor = [Path(v).resolve() for v in sys.argv[1:]]
assert sha256(predecessor.read_bytes()).hexdigest() == "daa653b37e81f825b2535c2f6ff1bc9e7b6733eed09ea8a0421790a66890a706"

def compare(args, expected, expected_stdout=None, malformed=False):
    before = subprocess.run([sys.executable, "-B", predecessor, *args], capture_output=True)
    after = subprocess.run([binary, *args], capture_output=True)
    assert before.returncode == after.returncode == expected, (args, before, after)
    assert before.stdout == after.stdout, (args, before.stdout, after.stdout)
    if malformed:
        assert before.stderr and after.stderr
    else:
        assert not before.stderr and not after.stderr
    if expected_stdout:
        assert sha256(after.stdout).hexdigest() == expected_stdout

compare(["--selftest"], 0)
compare([Path(__file__).with_name("wave-83.json")], 0, "da31fa1a5e9404e2b491cc942976c3ca36b9e1406dfb1eca1a7427414b5c7074")
with TemporaryDirectory(prefix="scan result ") as tmp:
    sample = Path(tmp)/"seat envelope.json"
    def run(group, field, values, status):
        sample.write_text(json.dumps({"conclusion": {group: [{field: value} for value in values]}}))
        compare([sample], status)
    for group, field in (("settle_rows","justification"), ("cover_rows","clause_text"),
                         ("content_candidates","witness"), ("content_candidates","lean_statement"),
                         ("content_candidates","dominator_check")):
        run(group,field,["same"]*3+list("abcde"),0)
        run(group,field,["same"]*4+list("abcd"),1)
    for text in ("'𐀀'\n\t\\xyz"*27, {"δ": [True, None, 9]}, 10**101, "\ud800"):
        run("settle_rows","justification",[text]*4+[None,"other"],1)
    run("settle_rows","justification",["first","second","second","second","first","first"],1)
    run("settle_rows","justification",[None,"",""],0)
    sample.write_text(json.dumps({"conclusion":{"content_candidates":[dict(witness="w",lean_statement="s",dominator_check="d")]*103,"settle_rows":[{"justification":"same"}]*10}}))
    compare([sample],1)
    for raw in (b"[]",b"{",b'{"conclusion":{"settle_rows":[42]}}'):
        sample.write_bytes(raw)
        compare([sample],1,malformed=True)
    compare([Path(tmp)/"missing"],1,malformed=True)
    compare(["missing","--selftest"],0)
print("PASS scan preflight. Published wave 83 fields, four repeated fields, original selftest, scalar formatting, ties, malformed inputs and paths with spaces.")
