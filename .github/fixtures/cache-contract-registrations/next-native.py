"""Prepare the four producer reports saved by the accepted ordinary host on this architecture."""
import hashlib
import io
from zipfile import ZipFile

def select_native_reports():
    expected = native_spec.get("native_reports")
    if expected is None:
        return
    platform_key = {"Darwin":"macos-26", "Linux":"ubuntu-24.04-arm"}[platform.system()]
    artifact = expected[platform_key]
    data = subprocess.check_output([
        "gh","api","--allow-escape-sequences",
        "repos/the-omega-institute/trureturing/actions/artifacts/"+str(artifact["id"])+"/zip"])
    assert "sha256:"+hashlib.sha256(data).hexdigest() == artifact["digest"]
    reports = Path(os.environ["RUNNER_TEMP"])/"declared-template-native-reports"
    reports.mkdir()
    with ZipFile(io.BytesIO(data)) as z:
        hashes = json.loads(z.read("production-archives.json"))
        assert hashes == artifact["reports"]
        for name,digest in hashes.items():
            contents=z.read("production-archives/"+name+".zip")
            assert hashlib.sha256(contents).hexdigest() == digest
            (reports/(name+".zip")).write_bytes(contents)
    env["FOURIER_BRIDGE_SOURCE_ARTIFACTS"] = str(reports)
