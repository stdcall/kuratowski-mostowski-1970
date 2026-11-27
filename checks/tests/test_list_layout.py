"""Measure list indentation and spacing in the rendered book and a nested list."""
from pathlib import Path
import subprocess
import tempfile
import unittest

import pymupdf

ROOT = Path(__file__).resolve().parents[2]


class ListLayout(unittest.TestCase):
    def test_properties_and_examples(self):
        with pymupdf.open(ROOT / "build/kuratowski-mostowski-1970.pdf") as doc:
            start = next(n - 1 for _, title, n in doc.get_toc()
                         if "Элиминация порядковых" in title)
            # The definition can start on either side of a page break.
            pages = list(doc.pages(start, start + 3))
            page = next(p for p in pages if p.search_for("Каждый его элемент"))
            examples_page = next(p for p in pages if p.search_for("Примеры п. ч. Н."))
            first, = page.search_for("Каждый его элемент")
            def margin(p):
                return min(w[0] for w in p.get_text("words")
                           if 52 < w[1] < p.rect.height - 60)

            # Justification can split the search result into several rectangles.
            examples = examples_page.search_for("Примеры п. ч. Н.")[0]
            self.assertAlmostEqual(examples.x0 - margin(examples_page), 13, delta=0.8)
            following = examples_page.search_for("Выведем еще несколько")
            if following:
                spans = [span for block in examples_page.get_text("dict")["blocks"]
                         for line in block.get("lines", []) for span in line["spans"]]
                next_baseline = next(s["origin"][1] for s in spans if "Выведем" in s["text"])
                # Last full-size glyph in the examples; exclude subscript baselines.
                preceding = max(s["origin"][1] for s in spans
                                if s["text"].strip() and s["size"] >= 9.9
                                and examples.y0 < s["origin"][1] < next_baseline - 1)
                self.assertGreaterEqual(next_baseline - preceding, 14)
            markers = []
            for p in doc.pages(page.number, examples_page.number + 1):
                left = margin(p)
                for word in p.get_text("words"):
                    if p.number == page.number and word[1] < first.y0 - 2:
                        continue
                    if p.number == examples_page.number and word[1] >= examples.y0:
                        continue
                    if word[4] in ("1.", "2.", "3.", "4.") and abs(word[0] - left - 10) < 1:
                        markers.append((p.number, word))
            self.assertEqual([word[4] for _, word in markers], ["1.", "2.", "3.", "4."])
            self.assertGreater(first.x0 - markers[0][1][2], 4)
            for (previous_page, previous), (next_page, following) in zip(markers, markers[1:]):
                if previous_page == next_page:
                    self.assertGreater(following[1] - previous[1], 13)

    def test_native_lists_and_prose(self):
        source = '''
#import "/content/book-style.typ": book-style
#import "/content/statements.typ": fresh-par, definition
#show: book-style
Левая граница текста.
+ Первый пункт.
+ Второй пункт. \\
  Перенос внутри второго пункта.
  + Вложенный подпункт.

#fresh-par[Самостоятельный абзац.]

Обычный абзац после списка.

Соседний абзац основного текста.

- Первая формула.
- Вторая формула.

#definition(numbered: false)[Некоторое определение.]
#fresh-par[Следующий абзац.]

Поскольку
$ a = b, $
продолжение предложения начинается слева.
'''
        with tempfile.TemporaryDirectory(dir=ROOT / "build") as tmp:
            entry = Path(tmp) / "lists.typ"
            pdf = entry.with_suffix(".pdf")
            entry.write_text(source)
            subprocess.run(["typst", "compile", "--root", str(ROOT), "--ignore-system-fonts",
                            "--ignore-embedded-fonts", "--font-path", str(ROOT / "assets/fonts"),
                            str(entry), str(pdf)], check=True)
            with pymupdf.open(pdf) as doc:
                page = doc[0]
                def box(text):
                    found, = page.search_for(text)
                    return found

                margin = box("Левая").x0
                first, second = box("Первый"), box("Второй")
                self.assertAlmostEqual(first.x0, second.x0, delta=0.3)
                self.assertAlmostEqual(first.x0, box("Перенос").x0, delta=0.3)
                self.assertGreater(box("Вложенный").x0 - second.x0, 9)
                self.assertGreater(second.y0 - first.y0, 13)
                self.assertGreater(box("Вторая").y0 - box("Первая").y0, 13)
                self.assertAlmostEqual(box("Первая").x0 - margin, 10, delta=0.5)
                for word in ("Самостоятельный", "Следующий"):
                    self.assertAlmostEqual(box(word).x0 - margin, 13, delta=0.5)
                for a, b in (("Самостоятельный", "Обычный"), ("Обычный", "Соседний")):
                    self.assertGreaterEqual(box(b).y0 - box(a).y0, 14)
                self.assertGreater(box("Следующий").y0 - box("Некоторое").y0, 14)
                self.assertAlmostEqual(box("продолжение").x0, margin, delta=0.5)
