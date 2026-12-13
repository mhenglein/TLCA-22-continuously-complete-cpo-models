"""Build the TLCA 22 articles with Tectonic, and package their editable sources."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
PAPERS = HERE / "claims" if (HERE / "claims").is_dir() else HERE
EPOCH = "1797120000"
PACKAGE = "TLCA22-sources.zip"


def compile_paper(tex, work, cached):
    cmd = ["tectonic", "--keep-logs"]
    if cached:
        cmd.append("--only-cached")
    env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH)
    subprocess.run([*cmd, tex.name], cwd=work, env=env, timeout=120, check=True)
    log = (work / tex.with_suffix(".log").name).read_text(errors="replace")
    problems = [s for s in log.splitlines() if re.search(
        r"Missing character|Overfull \\[hv]box|undefined (references|citations)|"
        r"(Citation|Reference).*undefined|multiply defined|Token not allowed|"
        r"Font shape .* undefined|Label\(s\) may have changed", s)]
    if problems:
        raise ValueError(f"{tex.name}: {problems}")
    pdf = work / tex.with_suffix(".pdf").name
    if not pdf.is_file() or not pdf.stat().st_size:
        raise ValueError(f"No PDF for {tex.name}")
    print(f"Built {pdf.name}", flush=True)
    return pdf


def package(inputs, output):
    # Store source files verbatim with stable timestamps and permissions.
    with zipfile.ZipFile(output, "w") as archive:
        for path in sorted(inputs, key=lambda p: p.name):
            info = zipfile.ZipInfo(path.name, (2026, 12, 13, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, path.read_bytes())


def build(args):
    papers = {p.stem: p for p in PAPERS.glob("*.tex")}
    if not papers or any(name not in papers for name in args.papers):
        raise SystemExit(f"Choose papers from {sorted(papers)}")
    sources = [*papers.values(), PAPERS / "tlca22.sty", PAPERS / "BUILD.md",
               Path(__file__).resolve()]
    selected = args.papers or sorted(papers)
    with tempfile.TemporaryDirectory(prefix="TLCA-22-articles-") as tmp:
        work = Path(tmp)
        shutil.copyfile(PAPERS / "tlca22.sty", work / "tlca22.sty")
        products = []
        for name in selected:
            tex = papers[name]
            shutil.copyfile(tex, work / tex.name)
            products.append(compile_paper(tex, work, args.cached))
        if not args.papers:
            package(sources, work / PACKAGE)
            products.append(work / PACKAGE)
        args.output.mkdir(parents=True, exist_ok=True)
        for p in products:
            shutil.copyfile(p, args.output / p.name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("papers", nargs="*", help="article names without .tex, default all")
    parser.add_argument("--cached", action="store_true", help="use only cached TeX files")
    parser.add_argument("--output", type=Path, default=PAPERS)
    build(parser.parse_args())
