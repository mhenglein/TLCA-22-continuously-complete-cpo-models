"""Compare the published editions to the five pre-LaTeX papers at a fixed commit.

Use a full checkout with Git and Poppler. The comparison is page by page.
A later update that changes a theorem should use its own reviewed text as baseline.
"""
from functools import cache
from pathlib import Path
import re
import subprocess
import tempfile
import unicodedata
from xml.etree import ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
BASE = "5a8b5fbfd438d17d76e674c894dffcc57027df50"
PAPERS = {"TLCA22": 7, "C007": 3, "C008": 4, "C009": 4, "C010": 3}
GITHUB = "https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/"


def run(*args):
    return subprocess.check_output(args, cwd=ROOT)


def pages(pdf):
    tree = ET.fromstring(run("pdftotext", "-bbox", pdf, "-"))
    for page in tree.findall(".//{*}page"):
        text = "".join(word.text or "" for word in page.findall(".//{*}word")
                       if 48 < float(word.attrib["yMin"]) < 780)
        # Keep subscript, superscript and mathematical characters distinct.
        for ligature in "ﬀﬁﬂﬃﬄ":
            text = text.replace(ligature, unicodedata.normalize("NFKC", ligature))
        yield re.sub(r"\s+", "", text)


def targets(pdf):
    return {line.split()[-1] for line in run("pdfinfo", "-url", pdf).decode().splitlines()
            if "Annotation" in line}


@cache
def source(rev, path):
    return run("git", "show", f"{rev}:{path}").decode().splitlines()


def check(name, count, folder):
    stem = f"research/claims/{name}"
    new = ROOT / (stem + ".pdf")
    previous = folder / new.name
    previous.write_bytes(run("git", "show", BASE + ":" + stem + ".pdf"))
    body = list(pages(new))
    old = list(pages(previous))
    if len(body) != count or len(old) != count:
        raise ValueError(f"{name}: page count changed")
    for number, (a, b) in enumerate(zip(old, body), 1):
        if not a or a != b:
            raise ValueError(f"{name}: text changed on page {number}")
    urls = targets(new)
    if not urls or urls != targets(previous):
        raise ValueError(f"{name}: link targets changed")
    lean = 0
    for url in sorted(urls):
        if not url.startswith(GITHUB):
            continue
        rev, path = url[len(GITHUB):].split("/", 1)
        if rev == "main":
            if not (ROOT / path).is_file():
                raise ValueError(url)
            continue
        match = re.fullmatch(r"(.+\.lean)#L(\d+)", path)
        if not match or not re.fullmatch("[a-f0-9]{40}", rev):
            raise ValueError(url)
        line = source(rev, match[1])[int(match[2]) - 1].strip()
        if not line or line.startswith(("--", "/-")):
            raise ValueError(url)
        lean += 1
    readme = (ROOT / "README.md").read_text()
    for ext in (".tex", ".pdf"):
        path = stem + ext
        if f"]({path})" not in readme or not (ROOT / path).is_file():
            raise ValueError(path)
    print(f"{name}: {count} pages, {len(urls)} targets, {lean} Lean references")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="TLCA-22-publication-") as directory:
        for title, size in PAPERS.items():
            check(title, size, Path(directory))
