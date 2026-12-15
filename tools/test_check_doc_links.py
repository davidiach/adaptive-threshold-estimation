"""Regression tests for the repository's Markdown navigation checks."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_doc_links as links  # noqa: E402


class NavigationTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.readme = self.root / "README.md"
        self.guide = self.root / "docs" / "User guide.md"
        self.guide.parent.mkdir()
        self.guide.write_text(
            "# Overview\n## See `foo_bar`!\n## See foo_bar!\n"
            '| <a id="old"></a> | <a name="legacy"></a> |\n',
            encoding="utf-8",
        )

    def scan(self, text):
        self.readme.write_text(text, encoding="utf-8")
        return links.check(self.root, [self.readme])

    def test_paths_references_and_fragments(self):
        self.assertEqual(self.scan(
            "# Start here\n[Local](#start-here) [Folder](docs/)\n"
            "[Heading](docs/User%20guide.md#see-foo_bar-1)\n"
            "[Same](<docs/User guide.md#see-foo_bar>)\n"
            "[Old](docs/User%20guide.md#%6Fld) [Reference][legacy]\n"
            "[legacy]: docs/User%20guide.md#legacy\n"
            "[URL](https://example.org)\n"
        ), (6, []))

    def test_parent_paths_and_source_line_links(self):
        (self.root / "paper(v6).tex").touch()
        self.guide.write_text(
            "# New <a id='old'></a>\n[New](#new) [Old](#old)\n"
            "[Source](../paper(v6).tex#L3)\n",
            encoding="utf-8",
        )
        self.assertEqual(links.check(self.root, [self.guide]), (3, []))

    def test_diagnostics_include_source_line(self):
        self.assertEqual(self.scan(
            "# Start here\n[Bad](docs/User%20guide.md#gone)\n"
            "![Missing](lost.png)\n[Outside](../)\n"
        ), (3, [
            "README.md:2: missing anchor: docs/User%20guide.md#gone",
            "README.md:3: missing repository path: lost.png",
            "README.md:4: missing repository path: ../",
        ]))

    def test_code_does_not_create_links_or_targets(self):
        self.assertEqual(self.scan(
            "````md\n# Hidden\n```\n[Example](lost)\n````\n"
            "~~~\n[Example](lost)\n~~~\n`[Example](lost)`\n"
            "[Bad](#hidden)\n"
        ), (1, ["README.md:10: missing anchor: #hidden"]))


if __name__ == "__main__":
    unittest.main()
