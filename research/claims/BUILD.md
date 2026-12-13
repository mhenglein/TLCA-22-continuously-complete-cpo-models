# Build the articles

Each article has its own bibliography in the TeX source. The shared style supplies theorem numbering, fonts and links. No external figures, local font directories or bibliography downloads are needed.

Use Python 3.11 or later and Tectonic 0.17.0 with its standard TeX bundle. The first run may retrieve missing TeX packages. From the unzipped directory, run

```sh
python3 render_paper.py
```

From the repository root the equivalent command is

```sh
python3 research/render_paper.py
```

The default build compiles all papers in a temporary directory, sequentially with a two-minute timeout per paper. It also writes the source archive. Use `--output DIR` for a separate destination, `--cached` for offline use after the bundle is cached, or a name such as `TLCA22` to compile one paper only. The script sets a fixed build date. Other engine and bundle versions may produce different PDF bytes.

The [proof sources](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/main/standalone) are separate. Run `python3 standalone/check.py` from the repository root with Lean 4.36.0 to check them.
