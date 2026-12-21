"""Collect the overview and the studies with independent destinations.

Run after typesetting the overview. Requires PyMuPDF 1.26.6 (tested).
The individual studies remain usable and retain their local page numbers.
"""

from collections import Counter
from pathlib import Path

import pymupdf as pdf

HERE = Path(__file__).resolve().parent
VOLUME = HERE / "eevdf_fairness.pdf"
PARTS = [
    ("overview", "Overview", "Fairness in EEVDF and Linux"),
    ("automatic_eevdf", "A", "Automatic balancing"),
    ("pairwise_eevdf", "B", "Migration and hierarchy"),
    ("dynamic_eevdf", "C", "Changing workloads and GPS"),
    ("linux_eevdf", "D", "Recurring lag on one runqueue"),
    ("eevdf_ams", "E", "Early completion in the original algorithm"),
]
BASE = "https://github.com/vltanh/lean4-linux-eevdf/blob/main/docs/paper/"
INK = (6 / 255, 84 / 255, 112 / 255)
GRAY = (0.29, 0.34, 0.38)


def assemble():
    book = pdf.open()
    starts, contents, sections, links, labels = {}, [], [], [], []
    for stem, letter, title in PARTS:
        with pdf.open(HERE / (stem + ".pdf")) as src:
            offset = len(book)
            starts[BASE + stem + ".pdf"] = offset
            short = "Guide" if letter == "Overview" else letter
            heading = "Overview" if letter == "Overview" else f"Part {letter}"
            labels.append(
                {
                    "startpage": offset,
                    "prefix": short + "-",
                    "style": "D",
                    "firstpagenum": 1,
                }
            )
            contents.append([1, heading + ". " + title, offset + 1])
            for level, label, page_number in src.get_toc():
                contents.append([level + 1, label, offset + page_number])
            # Different TeX runs reuse named destinations such as section.1.
            # Resolve these inside each individual PDF before joining.
            for p in src:
                sections.append((heading, title))
                for link in p.get_links():
                    if link["kind"] == pdf.LINK_URI:
                        target = link["uri"]
                    elif link["kind"] in (pdf.LINK_NAMED, pdf.LINK_GOTO):
                        dst = link["page"]
                        assert 0 <= dst < len(src)
                        pos = link["to"]
                        if link["kind"] == pdf.LINK_NAMED:
                            pos = pos * src[dst].transformation_matrix
                        target = (offset + dst, pdf.Point(0, max(0, pos.y - 24)))
                    else:
                        raise ValueError(link)
                    links.append((offset + p.number, link["from"], target))
            book.insert_pdf(src, links=False)
    book.set_metadata(
        {
            "title": "Fairness in EEVDF and Linux",
            "subject": "Service bounds, counterexamples and formal verification",
            "keywords": "EEVDF, Linux, scheduling, Lean 4, GPS",
        }
    )
    book.set_toc(contents, collapse=1)
    book.set_page_labels(labels)
    for idx, (heading, title) in enumerate(sections):
        p = book[idx]
        assert p.rect.width == 612 and p.rect.height == 792
        assert max(b[3] for b in p.get_text("blocks")) < 739
        p.draw_line((79, 743), (533, 743), color=(0.77, 0.83, 0.85), width=0.5)
        tag = heading.upper() + "    /    " + title
        p.insert_text((79, 756), tag, fontname="helv", fontsize=8, color=GRAY)
        if idx:
            p.insert_text(
                (407, 756), "Reading guide", fontname="helv", fontsize=8, color=INK
            )
            links.append((idx, pdf.Rect(403, 746, 466, 761), (0, pdf.Point(0, 0))))
        folio = f"{idx + 1} / {len(book)}"
        x = 533 - pdf.get_text_length(folio, fontname="hebo", fontsize=8)
        p.insert_text((x, 756), folio, fontname="hebo", fontsize=8, color=INK)
    expected = Counter()
    for i, rect, target in links:
        if isinstance(target, str) and target in starts:
            target = (starts[target], pdf.Point(0, 0))
        if isinstance(target, str):
            data = {"kind": pdf.LINK_URI, "uri": target}
            expected[i, target] += 1
        else:
            page, point = target
            data = {"kind": pdf.LINK_GOTO, "page": page, "to": point}
            expected[i, page] += 1
        data["from"] = rect
        book[i].insert_link(data)
    book.save(VOLUME, garbage=4, deflate=True, use_objstms=1)
    with pdf.open(VOLUME) as check:
        actual = Counter()
        for p in check:
            for link in p.get_links():
                assert link["kind"] in (pdf.LINK_URI, pdf.LINK_GOTO)
                dest = link.get("uri", link.get("page"))
                actual[p.number, dest] += 1
        assert expected == actual
        assert len(check.get_toc()) == len(contents)
        assert len(check) == len(sections)
        print(
            f"Verified {len(check)} pages, {len(contents)} bookmarks, {len(links)} links."
        )
    book.close()


if __name__ == "__main__":
    assemble()
