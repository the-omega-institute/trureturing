"""Exercise the published gate with the FILEMAP job's actual receipt."""
import copy
import json
import os
import subprocess

observed = json.loads(os.environ["CHRONO_CI_NEEDS"])
binding = json.loads(os.environ["CHRONO_UNIT_BINDING"])
selected = json.loads(os.environ["CHRONO_UNIT_SELECTION"])
assert selected["filemap"] and binding["candidate"] != binding["base"]
producer = "chrono-filemap"
assert observed[producer]["result"] == "success"
receipt = json.loads(observed[producer]["outputs"]["receipt"])
assert receipt["unit"] == "filemap" and receipt["exit_code"] == 0
assert receipt["binding"] == binding


def verify(name, jobs, diagnostic=None):
    process = subprocess.run(
        ["chrono-ci", "check-unit-receipts"],
        capture_output=True,
        text=True,
        env=os.environ | {"CHRONO_CI_NEEDS": json.dumps(jobs)},
    )
    if diagnostic is None:
        process.check_returncode()
    elif process.returncode != 1 or diagnostic not in process.stderr:
        raise RuntimeError(f"{name} returned {process.returncode}: {process.stderr}")
    print(f"{name}: {process.returncode}")


def replace_receipt(changes):
    jobs = copy.deepcopy(observed)
    jobs[producer]["outputs"]["receipt"] = json.dumps(receipt | changes)
    return jobs


def add_job(row):
    jobs = copy.deepcopy(observed)
    assert not jobs["filemap"]["outputs"].get("receipt")
    jobs["filemap"]["outputs"]["receipt"] = json.dumps(row)
    return jobs


verify("actual selected jobs", observed)
rejection = "missing, extra, unsuccessful or mismatched CI unit receipt"
missing = copy.deepcopy(observed)
del missing[producer]["outputs"]["receipt"]
verify("missing FILEMAP receipt", missing, rejection)
verify("duplicate FILEMAP receipt", add_job(receipt), rejection)
verify("extra unit", add_job(receipt | {"unit": "probe-extra"}), rejection)
verify("old candidate", replace_receipt({"binding": binding | {"candidate": binding["base"]}}), rejection)
verify("nonzero FILEMAP exit", replace_receipt({"exit_code": 2}), rejection)
failed = copy.deepcopy(observed)
failed[producer]["result"] = "failure"
verify("failed comparison job", failed, f"receipt from unsuccessful job {producer}")
