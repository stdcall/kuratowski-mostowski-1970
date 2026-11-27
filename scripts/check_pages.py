"""Check navigation, folios and page contents in the two reading files."""
import json
from pathlib import Path
import re

import pymupdf

ROOT = Path(__file__).resolve().parents[1]
CONFIG = json.loads((ROOT / "config/project.json").read_text())
SECTION_COUNTS = (10, 10, 6, 12, 8, 5, 9, 8, 7, 11)


def check_page(doc, page):
    for x0, y0, x1, y1, word, *_ in page.get_text("words", clip=pymupdf.INFINITE_RECT()):
        assert x0 >= -0.5 and x1 <= page.rect.width + 0.5, (page.number + 1, word)
        assert y0 >= -0.5 and y1 <= page.rect.height + 0.5, (page.number + 1, word)
    for link in page.get_links():
        if link["kind"] == pymupdf.LINK_URI:
            assert link.get("uri"), (page.number + 1, link)
        elif link["kind"] in (pymupdf.LINK_GOTO, pymupdf.LINK_NAMED):
            target = link["page"]
            assert 0 <= target < len(doc), link
            point = link["to"]
            box = doc[target].rect
            assert -1 <= point.x <= box.width + 1 and -1 <= point.y <= box.height + 1, link
        else:
            raise ValueError(f"Unresolved or unsupported link on page {page.number + 1}: {link}")


def check_book():
    with pymupdf.open(ROOT / CONFIG["output"]) as doc:
        outline = doc.get_toc()
        assert doc.metadata["title"] == "Теория множеств"
        assert doc[0].get_label() == "" and not doc[0].get_images()
        assert doc[0].get_drawings(), "The cover has no drawing"
        assert all(page.rect == doc[1].rect for page in doc), "Inconsistent book trim size"
        headings = {title: p for level, title, p in outline}
        assert headings["От редактора перевода"] == 5
        assert headings["Предисловие к английскому изданию"] == 7
        assert headings["Глава I Алгебра множеств"] == 11
        for i in (5, 6, 7, 8, 9, 11):
            assert doc[i-1].get_label() == str(i), (i, doc[i-1].get_label())
        observed = []
        for level, title, _ in outline:
            if level == 1 and title.startswith("Глава "):
                observed.append(0)
            elif level == 2 and title.startswith("§"):
                observed[-1] += 1
                assert int(re.match(r"§\s*(\d+)", title)[1]) == observed[-1], title
        if CONFIG["stage"] == "final":
            assert tuple(observed) == SECTION_COUNTS, observed
            for name in ("Литература", "Указатель обозначений", "Именной указатель",
                         "Предметный указатель", "Оглавление"):
                assert name in headings, name
        for page in doc:
            check_page(doc, page)
            if page.number not in (0, 9):
                assert page.get_text().strip(), f"Unexpected blank sheet {page.number + 1}"
        print(f"{len(doc)} pages, {sum(observed)} sections, {len(outline)} bookmarks")
    entries = json.loads((ROOT / "corrections.json").read_text())["entries"]
    assert len({e["id"] for e in entries}) == len(entries)
    with pymupdf.open(ROOT / CONFIG["corrections_output"]) as doc:
        for page in doc:
            check_page(doc, page)
        text = "".join(p.get_text() for p in doc)
        assert text.count("Напечатано.") == len(entries)


if __name__ == "__main__":
    check_book()
