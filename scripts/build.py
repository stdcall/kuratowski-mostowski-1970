"""Compile and verify the reading edition before replacing its previous build."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

import pymupdf
from pypdf import PdfReader
from pypdf.generic import IndirectObject, NullObject
from pdf_fonts import check_fonts
from check_pages import check_page

ROOT = Path(__file__).resolve().parents[1]
CONFIG = json.loads((ROOT / "config/project.json").read_text())


def editor_files():
    settings = json.loads((ROOT / ".vscode/settings.json").read_text())
    pattern = settings["tinymist.outputPath"]
    pdf = Path(pattern.replace("$root", str(ROOT)).replace("$name", Path(CONFIG["entry"]).stem) + ".pdf")
    return pdf, pdf.with_suffix(".inputs")


def source_digest():
    checksum = hashlib.sha256()
    files = {ROOT / "corrections.json"}
    for folder in ("content", "config", "assets"):
        files.update(f for f in (ROOT / folder).rglob("*") if f.is_file())
    for path in sorted(files):
        checksum.update(path.relative_to(ROOT).as_posix().encode() + b"\0")
        checksum.update(hashlib.sha256(path.read_bytes()).digest())
    return checksum.hexdigest()


def normalize(root, original, pdf, depth=0):
    ref = root.get("/First")
    while ref is not None:
        node = ref.get_object()
        title = " ".join(str(node["/Title"]).split())
        title = CONFIG.get("bookmark_titles", {}).get(title, title)
        xref = node.indirect_reference.idnum
        if title != node["/Title"]:
            pdf.xref_set_key(xref, "Title", pymupdf.get_pdf_str(title))
        if "/A" in node:
            holder = node["/A"]
            assert holder["/S"] == "/GoTo"
            action = node.raw_get("/A")
            field = "A/D"
            if isinstance(action, IndirectObject):
                xref, field = action.idnum, "D"
            dest = holder["/D"]
        else:
            field, dest = "Dest", node["/Dest"]
        if isinstance(dest, str):
            dest = original.named_destinations[dest].dest_array
        assert dest[1] == "/XYZ" and len(dest) == 5
        page = dest[0].get_object()
        top = page["/MediaBox"][3] if depth == 0 else dest[3]
        target = dest[0]
        pdf.xref_set_key(xref, field,
                         f"[{target.idnum} {target.generation} R /XYZ 0 {float(top):.6f} null]")
        normalize(node, original, pdf, depth + 1)
        ref = node.get("/Next")


def verify_outline(reader, items):
    for item in items:
        if isinstance(item, list):
            verify_outline(reader, item)
            continue
        dest = item.dest_array
        page = reader.get_destination_page_number(item)
        assert 0 <= page < len(reader.pages)
        assert dest[1] == "/XYZ" and len(dest) == 5 and dest[2] == 0
        assert isinstance(dest[4], NullObject)
        assert 0 <= dest[3] <= reader.pages[page].mediabox.top


def build(entry, output, exported=None):
    output = ROOT / output
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=output.parent) as temporary:
        raw, final = (Path(temporary) / f for f in ["typeset.pdf", "checked.pdf"])
        if exported is None:
            result = subprocess.run([
                "typst", "compile", "--root", ".", "--ignore-system-fonts",
                "--ignore-embedded-fonts", "--font-path", "assets/fonts",
                "--input", "stage=" + CONFIG["stage"], entry, raw,
            ], cwd=ROOT, text=True, capture_output=True)
            if result.returncode or "warning:" in result.stderr:
                raise RuntimeError(result.stderr)
        else:
            raw = exported
        original = PdfReader(raw)
        shutil.copyfile(raw, final)
        with pymupdf.open(final) as pdf:
            labels = original.root_object.get("/PageLabels")
            if labels is not None:
                for entry in labels.get_object()["/Nums"][1::2]:
                    if "/Type" in entry.get_object():
                        pdf.xref_set_key(entry.idnum, "Type", "null")
            if "/Outlines" in original.root_object:
                normalize(original.root_object["/Outlines"], original, pdf)
            pdf.save(final, incremental=True, encryption=pymupdf.PDF_ENCRYPT_KEEP,
                     no_new_id=True)
        reader = PdfReader(final)
        verify_outline(reader, reader.outline)
        assert reader.metadata == original.metadata
        assert reader.page_labels == original.page_labels
        assert len(reader.pages) == len(original.pages)
        for old, new in zip(original.pages, reader.pages):
            assert old.mediabox == new.mediabox and old.cropbox == new.cropbox
            assert old.rotation == new.rotation
            assert len(old.get("/Annots", [])) == len(new.get("/Annots", []))
            assert old.get_contents().get_data() == new.get_contents().get_data()
        check_fonts(final, output.name)
        with pymupdf.open(final) as doc:
            assert doc.metadata["title"] == original.metadata.title
            assert doc.metadata["author"] == original.metadata.author
            assert [page.get_label() for page in doc] == reader.page_labels
            for page in doc:
                assert not page.get_image_info(), f"Raster on page {page.number + 1}"
                check_page(doc, page)
        os.replace(final, output)
        print(f"{output.name}: {len(reader.pages)} pages")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action", nargs="?", default="build",
                        choices=("build", "corrections", "editor-prepare", "editor-finish"))
    action = parser.parse_args().action
    if action == "editor-prepare":
        pdf, state = editor_files()
        pdf.parent.mkdir(parents=True, exist_ok=True)
        pdf.unlink(missing_ok=True)
        state.write_text(source_digest())
        return
    raw = None
    if action == "editor-finish":
        raw, state = editor_files()
        if state.read_text() != source_digest():
            raise RuntimeError("The sources were modified during export.")
    jobs = [(CONFIG["corrections_entry"], ROOT / CONFIG["corrections_output"], None)]
    if action != "corrections":
        jobs.insert(0, (CONFIG["entry"], ROOT / CONFIG["output"], raw))
    # An error in the corrections must leave the last verified pair available.
    outdir = jobs[0][1].parent
    outdir.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=outdir) as staging:
        for entry, output, exported in jobs:
            build(entry, Path(staging) / output.name, exported)
        for _, output, _ in jobs:
            output.parent.mkdir(parents=True, exist_ok=True)
            os.replace(Path(staging) / output.name, output)


if __name__ == "__main__":
    main()
