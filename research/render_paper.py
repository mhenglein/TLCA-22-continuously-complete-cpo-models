"""Render the main paper, C007, C008, C009 or C010. Requires ReportLab and the DejaVu TTF family."""
import argparse
import re
from pathlib import Path
from typing import NamedTuple
from xml.sax.saxutils import escape

from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics as fonts
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

CLAIMS = Path(__file__).parent / "claims"
REPO = "https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models"


class Paper(NamedTuple):
    title: str
    proof: str
    sections: tuple[str, ...]
    pages: int


PAPERS = {
    "TLCA22": Paper("All conversion classes inside one semantic class",
                    "1038fd6b8954b49bea2ee06ab0ed46c66622b3ec", ("C005", "C006", "C003", "C004"), 7),
    "C007": Paper("A λ-model with every binary test",
                  "30318f987ac4f10c5623c4f817dc61a7d9bd6ac6", ("C007",), 3),
    "C008": Paper("An extensional λ-model with a missing continuous symmetry",
                  "0c6d5c12847dc8023d4f69dfdfed39eb26890ef1", ("C008",), 4),
    "C009": Paper("A rigid extensional λ-model with a missing continuous map",
                  "d978561004ad5c0cc7d5b5e02d28211c6f0c62a4", ("C009",), 4),
    "C010": Paper("Three outputs suffice through six",
                  "3a6a882898d3d6a6b7d628375cb7c534ff51ad36", ("C010",), 3),
}
W, H = A4
X = 44
WIDTH = W - 2 * X
ACCENT, INK, MUTED = "#007064", "#17283A", "#485C70"


def target(url, proof):
    if url.startswith("../../"):
        return f"{REPO}/blob/{proof}/{url[6:]}"
    if url.startswith("https://"):
        return url
    return f"{REPO}/blob/main/research/claims/{url}"


def rich(s, proof):
    text = re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", escape(s))
    return re.sub(r"\[(.+?)\]\(([^)]+)\)",
                  lambda m: f'<link href="{target(m[2], proof)}" color="{ACCENT}">{m[1]}</link>',
                  text)


def parts(section, size, proof):
    for p in section.strip().split("\n\n"):
        if p.startswith("[") and p.count("](") >= 1:
            yield "links", Paragraph(rich(p, proof), ParagraphStyle(
                "links", fontName="Sans", fontSize=9, leading=12))
        elif p.startswith("    "):
            yield "math", [line[4:].rstrip() for line in p.splitlines()]
        else:
            yield "body", Paragraph(rich(p, proof), ParagraphStyle(
                "body", fontName="Body", fontSize=size, leading=size*1.29,
                textColor=HexColor(INK), splitLongWords=False))


def paint(c, paper, section, i, size, draw):
    heading, body = section.split("\n", 1)
    heading = heading.split(". ", 1)[1]
    y = H - 102

    def line(x, y, text, face="Sans", pt=9, color=MUTED):
        if draw:
            if fonts.stringWidth(text, face, pt) + x > W - X + 1:
                raise ValueError("Line too long " + text)
            c.setFillColor(HexColor(color))
            c.setFont(face, pt)
            c.drawString(x, y, text)

    line(X, H-36, "TLCA 22    /    " + paper.title, "Strong", 9.5, ACCENT)
    line(W-X-72, H-36, "13 DEC 2026", "Sans", 9)
    line(X, H-80, heading, "Strong", 20, INK)
    line(X, 29, "TLCA 22     /     Independent proof     /     Lean 4.36.0", "Sans", 8.5)
    line(W-X-33, 29, f"{i}  /  {paper.pages}", "Strong", 9, ACCENT)
    if draw:
        c.setStrokeColor(HexColor("#BACECF"))
        c.line(X, H-48, W-X, H-48)
        c.line(X, 48, W-X, 48)
    for kind, p in parts(body, size, paper.proof):
        if kind == "math":
            height = len(p) * 15 + 14
            if draw:
                c.setFillColor(HexColor("#EAF4F1"))
                c.roundRect(X, y-height, WIDTH, height, 4, stroke=0, fill=1)
            y -= 17
            for s in p:
                line(X+11, y, s, "Mono", 10.2, INK)
                y -= 15
            y -= 5
        else:
            _, height = p.wrap(WIDTH, H)
            y -= height
            if draw:
                p.drawOn(c, X, y)
            y -= 8
    return y


def render(fontdir, name):
    paper = PAPERS[name]
    for face, family in {"Body": "Serif", "Bold": "Serif-Bold", "Sans": "Sans",
                       "Strong": "Sans-Bold", "Mono": "SansMono"}.items():
        fonts.registerFont(TTFont(face, str(fontdir / ("DejaVu" + family + ".ttf"))))
    fonts.registerFontFamily("Body", normal="Body", bold="Bold")
    c = Canvas(str(CLAIMS / (name + ".pdf")), pagesize=A4, invariant=1)
    c.setTitle(paper.title)
    c.setAuthor("TLCA 22 verification project")
    i = 0
    for claim in paper.sections:
        source = (CLAIMS / (claim + ".md")).read_text(encoding="utf-8")
        for section in source.split("\n## ")[1:]:
            i += 1
            for face in ("Body", "Bold", "Mono"):
                missing = {s for s in section if not s.isspace()
                           and ord(s) not in fonts.getFont(face).face.charWidths}
                if missing:
                    raise ValueError((face, missing))
            size = 11.8
            while paint(c, paper, section, i, size, False) < 51:
                size = round(size - 0.1, 1)
                if size < 9.3:
                    raise ValueError(f"Page {i} overflows")
            y = paint(c, paper, section, i, size, True)
            print(f"Page {i}   {size} pt   last baseline above {y:.0f} pt")
            c.showPage()
    if i != paper.pages:
        raise ValueError("Unexpected section count")
    c.save()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fontdir", type=Path)
    parser.add_argument("paper", nargs="?", choices=PAPERS, default="TLCA22")
    args = parser.parse_args()
    render(args.fontdir, args.paper)
