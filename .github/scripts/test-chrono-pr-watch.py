"""Exercise the host adapter against the actual native or Verus-compiled decision program."""
import importlib.util
import sys
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location("watch", Path(__file__).with_name("chrono-pr-watch.py"))
watch = importlib.util.module_from_spec(spec)
spec.loader.exec_module(watch)
POLICY = Path(sys.argv.pop(1)).resolve()
HEAD = "a" * 40
BASE = "integration-case"
REPO = "owner/repository"


class WatchTests(unittest.TestCase):
    def branch(self):
        return {"name": BASE, "protected": True, "protection": {"required_status_checks": {
            "contexts": ["test"], "checks": [{"context": "build"}, {"context": "test"}]}}}

    def test_protection(self):
        self.assertEqual(watch.required_checks(self.branch(), BASE), ["build", "test"])
        for field, val in [("protected", False), ("name", "dev"), ("protection", {})]:
            with self.subTest(field=field), self.assertRaises((ValueError, KeyError)):
                watch.required_checks({**self.branch(), field: val}, BASE)

    def result(self, outcome="passed", rc=0, states=("SUCCESS", "SUCCESS"), **changes):
        response = dict(schema="chrono-pr-result/v3", command="pr-watch", repository=REPO, base=BASE,
                        pr=42, expected_head=HEAD, observed_head=HEAD, pr_state="OPEN",
                        command_exit_code=rc, outcome=outcome, checks=[
                            {"name": name, "state": state} for name, state in zip(["build", "test"], states)])
        return watch.decide(POLICY, {**response, **changes}, rc, REPO, BASE, 42, HEAD, ["build", "test"])

    def test_green_needs_exact_set_and_identity(self):
        self.assertEqual(self.result(), (0, "outcome=green"))
        for fields in (dict(observed_head="b"*40), dict(states=["SUCCESS"]), dict(base="dev"),
                       dict(checks=[{"name": "test", "state": "SUCCESS"}]*2), dict(repository="other/repo")):
            with self.subTest(fields=fields):
                self.assertEqual(self.result(**fields)[0], 69)

    def test_terminal_and_unknown(self):
        for state in ("FAILURE", "SKIPPED", "NEUTRAL"):
            self.assertEqual(self.result("failed", 1, [state, "SUCCESS"]),
                             (1, f"outcome=red check=build state={state}"))
        self.assertEqual(self.result("closed", 1, [], pr_state="CLOSED"), (4, "outcome=closed"))
        self.assertEqual(self.result("conflict", 1, [], mergeable="CONFLICTING")[0], 1)
        self.assertEqual(self.result("stale", 4, [], observed_head="b"*40)[0], 4)
        self.assertEqual(self.result("unknown", 2, ["PENDING", "MISSING"],
                                    notification_deadline_reached=True),
                         (124, "outcome=timeout pending=1 missing=1"))
        self.assertEqual(self.result("unknown", 2, ["PENDING", "MISSING"])[0], 69)


if __name__ == "__main__":
    unittest.main()
