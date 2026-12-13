"""Compile the editable TLCA 22 papers with Tectonic and DejaVu fonts."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

CLAIMS = Path(__file__).resolve().parent / "claims"
FONTS = ("DejaVuSans", "DejaVuSans-Bold", "DejaVuSerif", "DejaVuSerif-Bold", "DejaVuSansMono")
PAPERS = {"TLCA22": 7, "C007": 3, "C008": 4, "C009": 4, "C010": 3, "C011": 4, "C012": 6, "C013": 5}


def build(args, directory):
    for font in FONTS:
        shutil.copyfile(args.fontdir / (font + ".ttf"), directory / (font + ".ttf"))
    shutil.copyfile(CLAIMS / "tlca22.sty", directory / "tlca22.sty")
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797120000")
    for paper in args.papers or PAPERS:
        source = paper + ".tex"
        shutil.copyfile(CLAIMS / source, directory / source)
        command = ["tectonic", "--keep-logs"]
        if args.cached:
            command.append("--only-cached")
        subprocess.run(command + [source], cwd=directory, env=env, check=True, timeout=120)
        log = (directory / (paper + ".log")).read_text(errors="replace")
        problems = [line for line in log.splitlines()
                    if re.search(r"Missing character|Overfull \\[hv]box|undefined references", line)]
        if problems:
            raise ValueError(f"{paper}: {problems}")
        pdf = directory / (paper + ".pdf")
        info = subprocess.check_output(["pdfinfo", pdf], text=True, env=dict(env, LC_ALL="C"))
        pages = int(re.search(r"^Pages:\s+(\d+)$", info, re.M)[1])
        if pages != PAPERS[paper]:
            raise ValueError(f"{paper}: expected {PAPERS[paper]} pages, got {pages}")
        print(f"{paper}: {pages} pages", flush=True)
    args.output.mkdir(parents=True, exist_ok=True)
    for paper in args.papers or PAPERS:
        pdf = paper + ".pdf"
        shutil.copyfile(directory / pdf, args.output / pdf)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fontdir", type=Path, help="directory containing the DejaVu TTF files")
    parser.add_argument("papers", nargs="*", help="paper names (default: all)")
    parser.add_argument("--cached", action="store_true", help="use only a cached TeX bundle")
    parser.add_argument("--output", type=Path, default=CLAIMS)
    options = parser.parse_args()
    for name in options.papers:
        if name not in PAPERS:
            parser.error(f"Unknown paper {name}. Choose from {', '.join(PAPERS)}")
    with tempfile.TemporaryDirectory(prefix="TLCA-22-papers-") as temp:
        build(options, Path(temp))
