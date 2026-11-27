"""Check the visible space around a diagram at the end of a theorem."""
from pathlib import Path
import subprocess
import tempfile
import unittest

import pymupdf

ROOT = Path(__file__).resolve().parents[2]


class DiagramSpacing(unittest.TestCase):
    def test_projective_classes_clear_surrounding_text(self):
        source = '''
#import "/content/book-style.typ": book-style
#import "/content/statements.typ": theorem, proof
#import "/content/diagrams/10-06-projective-ladder.typ": projective-ladder
#show: book-style
#theorem[Включения показаны на схеме.
  #projective-ladder(extend-arrows: false)
]
#proof[Рассмотрим первый класс.]
'''
        with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
            entry = Path(directory) / "sample.typ"
            output = entry.with_suffix(".pdf")
            entry.write_text(source)
            subprocess.run(["typst", "compile", "--root", str(ROOT),
                            "--ignore-system-fonts", "--ignore-embedded-fonts",
                            "--font-path", str(ROOT / "assets/fonts"),
                            str(entry), str(output)], check=True)
            with pymupdf.open(output) as doc:
                self.assertEqual(len(doc), 1)
                page = doc[0]
                first, = page.search_for("схеме.")
                last, = page.search_for("Доказательство.")
                clip = pymupdf.Rect(25, first.y0, page.rect.width - 25, last.y1)
                raster = page.get_pixmap(clip=clip, matrix=pymupdf.Matrix(3, 3),
                                         colorspace=pymupdf.csGRAY)
                data = raster.samples
                rows = [min(data[i:i+raster.width]) < 140
                        for i in range(0, len(data), raster.width)]
                # Locate text ink from its baseline side. Ascenders and
                # diacritics can form separate runs above the body of a line.
                def gap_after_text(box, step):
                    row = int((box.y0 + box.height * 0.55) * 3) - raster.y
                    while not rows[row]:
                        row -= step
                    while rows[row]:
                        row += step
                    start = row
                    while not rows[row]:
                        row += step
                    return abs(row - start) / 3

                self.assertGreaterEqual(gap_after_text(first, 1), 6)
                self.assertGreaterEqual(gap_after_text(last, -1), 6)
