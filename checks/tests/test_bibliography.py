"""Bibliographic data must reach the PDF without editing Typst markup."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

import fitz

ROOT = Path(__file__).resolve().parents[2]


class BibliographySource(unittest.TestCase):
    def test_mutations_and_native_links(self):
        with tempfile.TemporaryDirectory(prefix="set-theory-bib-", dir="/tmp") as tmp:
            root = Path(tmp)
            shutil.copytree(ROOT / "content", root / "content")
            shutil.copytree(ROOT / "assets/fonts", root / "assets/fonts")
            bib_path = root / "content/references.bib"
            bib = bib_path.read_text()
            (root / "sample.typ").write_text(
                '#import "content/bibliography-style.typ": render-bibliography\n'
                '#set text(font: "Libertinus Serif", size: 10pt)\n'
                '#set page(numbering: "1")\n'
                '#show ref: it => {\n'
                '  metadata((kind: "cross-reference", target: str(it.target)))\n'
                '  it\n'
                '}\n'
                'First mention @bib:Banach1924.\n'
                'Repeated mention @bib:Banach1924.\n'
                '#pagebreak()\n'
                'Second-page mention @bib:Banach1924.\n'
                '#pagebreak()\n'
                '#render-bibliography()\n'
            )

            def compile_pdf(name):
                result = subprocess.run(
                    ["typst", "compile", "--root", str(root),
                     "--ignore-system-fonts", "--font-path",
                     str(root / "assets/fonts"), str(root / "sample.typ"),
                     str(root / name)], capture_output=True, text=True,
                )
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stderr, "")
                with fitz.open(root / name) as doc:
                    text = " ".join(" ".join(p.get_text().split()) for p in doc)
                    uris = {link["uri"] for page in doc for link in page.get_links()
                            if "uri" in link}
                    links = [(i, link) for i, page in enumerate(doc)
                             for link in page.get_links() if "page" in link]
                return text, uris, links

            before, uris, links = compile_pdf("before.pdf")
            self.assertIn("Un théorème sur les transformations biunivoques", before)
            self.assertIn("236–239", before)
            self.assertIn("https://doi.org/10.4064/fm-6-1-236-239", uris)
            # Two distinct source pages, excluding the bibliography itself.
            self.assertIn("[1, 2]", before)
            backwards = [link for page, link in links if page >= 2]
            self.assertEqual({link["page"] for link in backwards}, {0, 1})
            self.assertEqual(len(backwards), 2)
            # The three native citations resolve to a bibliography page.
            self.assertEqual(len([link for page, link in links if page < 2]), 3)
            changed = bib.replace(
                "title = {Un théorème sur les transformations biunivoques}",
                "title = {Bibliography mutation probe}", 1,
            ).replace("author = {Banach, S.}",
                      "author = {Changedauthor, S.}", 1)
            changed = changed.replace("pages = {236–239}",
                                      "pages = {9001–9002}", 1)
            changed = changed.replace("year = {1924}", "year = {2099}", 1)
            changed = changed.replace("pages = {133–145}",
                                      "pages = {8001–8002}", 1)
            changed = changed.replace("doi = {10.4064/fm-6-1-236-239}",
                                      "doi = {10.1234/mutation-probe}", 1)
            changed = changed.replace("userb = {Fund. Math.}",
                                      "shortjournal = {Journal mutation probe}", 1)
            bib_path.write_text(changed)
            after, uris, _ = compile_pdf("after.pdf")
            for text in ("Bibliography mutation probe", "Changedauthor",
                         "9001–9002", "2099", "8001–8002",
                         "Journal mutation probe"):
                self.assertIn(text, after)
            self.assertNotIn("Un théorème sur les transformations biunivoques", after)
            self.assertIn("https://doi.org/10.1234/mutation-probe", uris)
            self.assertNotIn("https://doi.org/10.4064/fm-6-1-236-239", uris)

    def test_single_data_source(self):
        source = (ROOT / "content/bibliography.typ").read_text()
        self.assertEqual(source.strip(),
                         '#import "bibliography-style.typ": render-bibliography\n'
                         '\n#render-bibliography()')
        bib = (ROOT / "content/references.bib").read_text()
        keys = re.findall(r"^@\w+\{([^,]+),", bib, re.M)
        self.assertEqual(len(keys), len(set(keys)))
        self.assertEqual(len(keys), 162)
        numbered_keys = [key for key, fields in re.findall(
            r"^@\w+\{([^,]+),(.*?)^\}", bib, re.M | re.S
        ) if re.search(r"^  usera =", fields, re.M)]
        layout = (ROOT / "content/bibliography-style.typ").read_text()
        entries = re.findall(r'#bib-entry\("([^"\n]+)"\)\s*<bib:([^>]+)>', layout)
        self.assertEqual(len(numbered_keys), 159)
        self.assertEqual(entries, [(key, key) for key in numbered_keys])


if __name__ == "__main__":
    unittest.main()
