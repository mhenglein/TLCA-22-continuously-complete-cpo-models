"""Audit the academic edition with Python 3.11+, Poppler and a full Git history.

The preceding edition supplies a minimum set of link targets, not a page template.
Mathematical comparisons and visual checks are independent of this program.
"""
from functools import cache
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.parse import unquote
from xml.etree import ElementTree as ET
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
BASE = "ab08ce8f19b48e8717c2b56ec6e18fc4e8092dad"
CLAIMS = ROOT / "research" / "claims"
SITE = "https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/"
ZIP = CLAIMS / "TLCA22-sources.zip"


def run(*cmd):
    return subprocess.check_output(cmd, cwd=ROOT)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def targets(pdf):
    return {line.split()[-1] for line in run("pdfinfo", "-url", pdf).decode().splitlines()
            if "Annotation" in line}


@cache
def source(revision, path):
    return run("git", "show", f"{revision}:{path}").decode().splitlines()


@cache
def check_url(url):
    require(url.startswith(("https://", "http://")), url)
    if not url.startswith(SITE):
        return False
    match = re.fullmatch(r"(blob|tree)/([a-f0-9]{40}|main)(?:/([^#]+))?(?:#L(\d+))?",
                         unquote(url[len(SITE):]))
    require(match, url)
    kind, rev, path, number = match.groups()
    if rev == "main":
        target = ROOT / (path or "")
        require(target.is_file() if kind == "blob" else target.is_dir(), url)
    else:
        run("git", "cat-file", "-e", f"{rev}:{path or ''}")
    if number:
        require(rev != "main" and path.endswith(".lean"), url)
        lines = source(rev, path)
        index = int(number) - 1
        require(0 <= index < len(lines), url)
        line = lines[index].strip()
        require(line and not line.startswith(("--", "/-")), url)
        return True
    return False


def check_pages(pdf):
    tree = ET.fromstring(run("pdftotext", "-bbox", pdf, "-"))
    pages = tree.findall(".//{*}page")
    require(pages, pdf)
    for i, page in enumerate(pages, 1):
        width, height = (float(page.get(k)) for k in ("width", "height"))
        require(abs(width - 595.28) < 1 and abs(height - 841.89) < 1, pdf)
        words = page.findall(".//{*}word")
        require(len(words) > 1, f"{pdf.name} empty page {i}")
        for word in words:
            require(72 < float(word.get("xMin")) <= float(word.get("xMax")) < width - 72,
                    f"{pdf.name} page {i}: {word.text} outside horizontal margins")
    fonts = run("pdffonts", pdf).decode().splitlines()[2:]
    require(any("LMRoman" in f for f in fonts), pdf)
    require(all(f.split()[-5] == "yes" for f in fonts), f"{pdf.name}: unembedded font")
    return len(pages)


def check(tex, previous, folder):
    pdf = tex.with_suffix(".pdf")
    count = check_pages(pdf)
    urls = targets(pdf)
    old = set()
    if pdf.name in previous:
        historical = folder / pdf.name
        historical.write_bytes(run("git", "show", f"{BASE}:{pdf.relative_to(ROOT)}"))
        old = targets(historical)
        require(old <= urls, f"{pdf.name} lost links: {sorted(old - urls)}")
    lean = sum(check_url(url) for url in sorted(urls))
    body = tex.read_text()
    links = set(re.findall(r"\\lean\{(\w+)\}\{(\d+)\}", body))
    rev = re.search(r"\\newcommand\{\\proofrev\}\{([a-f0-9]{40})\}", body)
    require(rev and links, f"{pdf.name} missing proof revision or links")
    expected = {f"{SITE}blob/{rev[1]}/standalone/{module}.lean#L{number}"
                for module, number in links}
    require(expected <= urls, f"{pdf.name} missing proof links: {sorted(expected - urls)}")
    require(r"\documentclass[11pt,a4paper]{article}" in body and
            r"\usepackage{tlca22}" in body and r"\begin{thebibliography}" in body,
            tex.name)
    require(not re.search(r"\\(sheet|clearpage|newpage|pagebreak)\b", body), tex.name)
    print(f"{tex.stem}  pages {count}  links {len(urls)}  retained {len(old)}  Lean {lean}")
    return count, len(urls), len(old), lean


def main():
    papers = sorted(CLAIMS.glob("*.tex"))
    previous = {Path(p).name for p in run("git", "ls-tree", "--name-only", BASE,
                                          "research/claims/").decode().splitlines()
                if p.endswith(".pdf")}
    pdfs = {p.with_suffix(".pdf") for p in papers}
    require(previous <= {p.name for p in pdfs}, "missing previous paper")
    require(pdfs == set(CLAIMS.glob("*.pdf")), "unmatched PDFs")
    with tempfile.TemporaryDirectory(prefix="TLCA-22-publication-") as tmp:
        counts = [check(p, previous, Path(tmp)) for p in papers]
    print("Totals (pages, links, retained, Lean)", tuple(map(sum, zip(*counts))))
    inputs = [*papers, CLAIMS / "tlca22.sty", CLAIMS / "BUILD.md",
              ROOT / "research" / "render_paper.py"]
    with ZipFile(ZIP) as archive:
        require(sorted(archive.namelist()) == sorted(p.name for p in inputs), ZIP)
        for file in inputs:
            require(archive.read(file.name) == file.read_bytes(), file.name)
    readme = (ROOT / "README.md").read_text()
    for path in [*papers, *pdfs, ZIP, CLAIMS / "BUILD.md"]:
        require(f"]({path.relative_to(ROOT)})" in readme, path)
    print(f"Checked {len(inputs)} standalone source files and all README paper links")


if __name__ == "__main__":
    main()
