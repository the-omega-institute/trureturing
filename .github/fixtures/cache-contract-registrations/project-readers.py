import json,os,subprocess
from pathlib import Path
spec=json.loads((Path(__file__).resolve().parent/'registration.json').read_bytes())
from xml.etree import ElementTree
def check_project(host, out, local, project, selection, label, expect):
    suite = project
    location = out / label
    location.mkdir()
    target = "TEST_PROJECT=tools/tests/" + suite + "/" + suite + ".csproj"
    p = subprocess.run(["make", "test-project", target, "TEST_FILTER=" + selection],
                       cwd=host, env=local | {"TEST_RESULTS_DIRECTORY": str(location)}, capture_output=True)
    (location / "stdout").write_bytes(p.stdout)
    (location / "stderr").write_bytes(p.stderr)
    rows = {}
    for trx in location.glob("invocation.*/*.trx"):
        for case in ElementTree.parse(trx).findall(".//{*}UnitTestResult"):
            assert case.get("testId") not in rows
            rows[case.get("testId")] = [case.get("testName"), case.get("outcome")]
    if expect:
        assert p.returncode == 0 and len(rows) == expect, (label, p.returncode, rows, p.stderr[-1800:])
        assert all(row[1] == "Passed" for row in rows.values())
    return {"exit": p.returncode, "tests": rows}
"""Run both installed historical readers and the nonempty host renderer on the selected tree."""
from contextlib import contextmanager
from hashlib import sha256
from tempfile import TemporaryDirectory
import base64
import json
import os
from pathlib import Path
import subprocess


@contextmanager
def substitute(path, value):
    original = path.read_bytes()
    try:
        path.write_bytes(value)
        yield
    finally:
        path.write_bytes(original)


def exercise_readers(host, out, spec, env):
    ref = spec["emit_reference"]
    assert not (host / ref["path"]).exists() and not (host / "Meta/tools-release.json").exists()
    rows = {}
    with TemporaryDirectory(dir=out.parent) as temp:
        temp = Path(temp).resolve()
        local = env | {"MISE_" + kind + "_DIR": str(temp / kind.lower()) for kind in ("DATA", "CACHE", "CONFIG", "STATE")}
        mise = ["mise", "--quiet", "-C", str(host / "Meta/admission-test-project")]
        subprocess.run([*mise, "install", "http:trureturing-admission"], env=local, check=True)
        release = Path(subprocess.check_output([*mise, "where", "http:trureturing-admission"], env=local, text=True).strip()).resolve(strict=True)
        assert release.is_relative_to(temp / "data")
        member = release / "project-tests/workflow" / ref["path"]
        assert sha256(member.read_bytes()).hexdigest() == ref["digest"]
        for project, data in ref["projects"].items():
            suite = "StrataLint." + project + ".Tests"
            def run(label):
                return check_project(host, out, local, suite, data["filter"], project + "-" + label, 0)
            present = run("present")
            assert present["tests"] == data["tests"]
            if project == "WorkflowScript":
                # The installed dispatch test has a historical failure. The other
                # three cases directly read or run this shell.
                assert present["exit"] != 0
                with substitute(member, b"#!/bin/bash\nexit 2\n"):
                    damaged = run("wrong-shell")
                assert damaged["tests"] == {key: [name, "Failed"] for key, (name, _) in data["tests"].items()}
            else:
                assert present["exit"] == 0
                profile = host / "Meta/scribe-emit/mise.toml"
                old = b"trureturing-harness-scribe/releases/"
                assert profile.read_bytes().count(old) == 1
                with substitute(profile, profile.read_bytes().replace(old, b"unselected-owner/releases/")):
                    damaged = run("wrong-issuer")
                expected = {k: [n, "Failed" if n.endswith("ScribeEmissionRemainsVisibleToTheExtractor") else s]
                            for k, (n, s) in data["tests"].items()}
                assert damaged["tests"] == expected
            assert damaged["exit"] != 0
            restored = run("restored")
            assert restored == present
            rows[project] = dict(present=present, damaged=damaged, restored=restored)
    blueprint = host / (ref["blueprint"] + ".scribe.cs")
    markdown = host / (ref["blueprint"] + ".md")
    canonical = markdown.read_bytes()
    assert len(canonical) == ref["markdown_bytes"] and sha256(canonical).hexdigest() == ref["markdown_sha256"]
    assert sha256(blueprint.read_bytes()).hexdigest() == ref["source_sha256"]
    paths = out / "fixture.paths"
    paths.write_bytes(os.fsencode(blueprint.relative_to(host)) + b"\0")
    altered = b"<!-- regenerate the historical emitter fixture -->\n" + canonical
    pin = host / "Meta/scribe-emit/mise.toml"
    current = pin.read_bytes()
    outputs = {}
    for label, config, code in (("selected", current, 0), ("rollback", base64.b64decode(spec["rollback_pin"]), 2), ("restored", current, 0)):
        with substitute(pin, config), substitute(markdown, altered):
            with (out / (label + ".log")).open("wb") as log:
                proc = subprocess.run(["make", "emit", "PATHS=" + str(paths)], cwd=host, env=env,
                                      stdout=log, stderr=subprocess.STDOUT)
            assert proc.returncode == code
            got = markdown.read_bytes()
            assert got == (canonical if code == 0 else altered)
            outputs[label] = dict(exit=code, bytes=len(got), digest=sha256(got).hexdigest())
            (out / (label + ".md")).write_bytes(got)
            assert not any((host / path).exists() for path in ("Meta/tools-release.json", "tools/.release-sha256", ref["path"]))
            assert not list((host / "build/tools-releases").glob("*.tar.gz"))
    result = dict(tree=spec["selected_tree"], readers=rows, emit=outputs)
    (out / "nonempty-167.json").write_text(json.dumps(result, indent=2) + "\n")

exercise_readers(Path.cwd(),Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations',spec,os.environ | {'PYTHONDONTWRITEBYTECODE':'1','MISE_TRUSTED_CONFIG_PATHS':str(Path.cwd()),'MISE_CEILING_PATHS':str(Path.cwd().parent)})
