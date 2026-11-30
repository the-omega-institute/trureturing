import contextlib
import io
import runpy
import unittest
from pathlib import Path

policy = runpy.run_path(str(Path(__file__).with_name("dev-issue.py")))
REPO = "example/project"
API = "https://api.github.com/repos/" + REPO
BODY = """## Problème <!-- dev-issue:problem -->
Les publications échouent.
## 方法 <!-- dev-issue:plan -->
增加发布前检查。
## 絵 <!-- dev-issue:diagram -->
```text
原稿 --> 検査 --> 公開
```
## Aceptación <!-- dev-issue:acceptance -->
Verificar una publicación de prueba.
"""


class DevIssueTests(unittest.TestCase):
    def setUp(self):
        self.issue = dict(body=BODY, number=41, repository_url=API, created_at="2030-01-01T00:00:00Z")
        self.pr = dict(body="Refs #41", head={"sha": "tip"}, base={"repo": {"url": API}},
                       created_at="2030-01-01T00:00:00Z")

    def check(self):
        responses = {f"repos/{REPO}/pulls/42": self.pr, f"repos/{REPO}/issues/41": self.issue}
        with contextlib.redirect_stdout(io.StringIO()) as log:
            policy["verify"](REPO, 42, "tip", responses.__getitem__)
        return log.getvalue()

    def test_multilingual_and_both_link_types(self):
        for keyword in ("Refs", "Closes"):
            self.pr["body"] = keyword + " #41"
            self.assertIn("issue #41, body SHA-256", self.check())

    def test_each_field_is_required(self):
        for field in policy["FIELDS"]:
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.issue["body"] = BODY.replace(f"dev-issue:{field}", "unmarked")
                self.check()

    def test_template_without_answers_fails(self):
        template = Path(__file__).parents[1] / "ISSUE_TEMPLATE" / "dev-change.md"
        self.issue["body"] = template.read_text()
        with self.assertRaisesRegex(ValueError, "problem"):
            self.check()

    def test_ignore_example_or_foreign_references(self):
        for body in ("", "<!--\nRefs #41\n-->", "```md\nCloses #41\n```",
                     "    Refs #41", "> Refs #41", "Refs other/project#41"):
            with self.subTest(body=body), self.assertRaisesRegex(ValueError, "Refs #123"):
                self.pr["body"] = body
                self.check()

    def test_quoted_heading_is_not_a_field(self):
        with self.assertRaisesRegex(ValueError, "problem"):
            policy["validate_body"]("```\n" + BODY.split("## 方法")[0] + "```\n" + BODY[BODY.index("## 方法"):])

    def test_empty_prose_and_invalid_diagram(self):
        for old, new in (("增加发布前检查。", "<!-- add plan -->"),
                         ("原稿 --> 検査 --> 公開", "A → B"), ("```text", "````text")):
            with self.subTest(old=old), self.assertRaises(ValueError):
                self.issue["body"] = BODY.replace(old, new)
                self.check()

    def test_wrong_object_repository_time_or_head(self):
        for update in ({"pull_request": {}}, {"repository_url": "moved"},
                       {"created_at": "2030-01-02T00:00:00Z"}, {"number": 13}):
            original = self.issue
            self.issue = dict(original, **update)
            with self.subTest(update=update), self.assertRaises(ValueError):
                self.check()
            self.issue = original
        self.pr["head"]["sha"] = "outdated"
        with self.assertRaisesRegex(ValueError, "head"):
            self.check()

    def test_api_failure_blocks_validation(self):
        self.pr["body"] = "Refs #33"
        with self.assertRaises(KeyError):
            self.check()


if __name__ == "__main__":
    unittest.main()
