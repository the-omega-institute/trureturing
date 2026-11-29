import importlib.util
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("history", Path(__file__).with_name("publication-history.py"))
history = importlib.util.module_from_spec(spec)
spec.loader.exec_module(history)

SOURCE = "1" * 40
CACHE = "lean-modules-" + SOURCE
TRUTH = "truth-release-" + "b" * 64


def release(tag, when, *assets):
    return {"tag": tag, "source": SOURCE, "published": when,
            "assets": [{"name": name, "available": time} for name, time in assets]}


class PublicationHistoryTests(unittest.TestCase):
    def test_uses_promotions_for_independent_cache_and_report(self):
        releases = [release(tag, "01", ("index.json", "02"), ("published.json", "09"))
                    for tag in (CACHE, CACHE + "-report", CACHE + "-part-2")]
        releases.append(release(TRUTH, "07", (TRUTH + ".tar.gz", "06"), ("truth-release-publication.v1.json", "06")))
        output = history.render(releases, {CACHE: "03", CACHE + "-report": "05"})
        self.assertLess(output.index("07 | [Truth"), output.index("05 | [Module report"))
        self.assertLess(output.index("05 | [Module report"), output.index("03 | [Compiler cache"))
        self.assertEqual(output.count("[part 2]"), 1)
        self.assertEqual(output.count("03 |"), 1)
        self.assertNotIn("09 |", output)
        self.assertNotIn("02 |", output)

    def test_partial_releases_and_verification_packs(self):
        staged = release(CACHE, "01", ("index.json", "02"))
        self.assertIsNone(history.publication(staged, {}))
        self.assertIsNone(history.publication(release(CACHE, "01"), {CACHE: "02"}))
        self.assertIsNone(history.publication(release(TRUTH, "01", ("truth-release-publication.v1.json", "02")), {}))
        self.assertIsNone(history.publication(release("scribe-resources-verify-" + SOURCE, "01", ("scribe-resources.zip", "02")), {}))

    def test_public_uploads_and_draft_first_bundles(self):
        for opened, archive, expected in [("02", "03", "03"), ("04", "03", "04")]:
            item = release(TRUTH, opened, (TRUTH + ".tar.gz", archive), ("truth-release-publication.v1.json", "02"))
            self.assertEqual(history.publication(item, {})[0], expected)

    def test_retains_first_promotion_across_the_activity_window(self):
        older = "lean-modules-" + "2" * 40
        events = [{"ref": "refs/heads/lean-modules-published", "activity_type": action,
                   "after": SOURCE, "timestamp": time} for action, time in (("push", "03"), ("branch_creation", "02"))]
        with tempfile.TemporaryDirectory() as directory, patch.object(history, "api", side_effect=[events, []]):
            output = Path(directory)
            (output / "promotions.json").write_text(history.json.dumps({older: "01"}))
            self.assertEqual(history.read_promotions(output), {older: "01", CACHE: "02"})


if __name__ == "__main__":
    unittest.main()
