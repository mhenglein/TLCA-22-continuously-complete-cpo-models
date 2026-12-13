# Reproducing the free-set step and the rank-six count

13 December 2026 · [Paper](../../research/claims/C020.pdf) · [Scope](../../research/claims/C020.md) · [Reviews](../../reviews/private.md) · [Final integration receipt](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/106)

## Clean proof

[Source](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/b282bd39ea07bdc81ee877f8091116aaa8e0055f) `b282bd39ea07bdc81ee877f8091116aaa8e0055f` · standalone tree `1d50b24cf8736a93076899ba09e02381e23ef10a` · [transcript](lean.txt). Lean 4.36.0 release `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` on arm64 macOS, Python 3.12.5. Use that Lean release on PATH. The script copies source to a fresh directory. No external Lean packages.

```sh
unset LEAN_PATH
LEAN_NUM_THREADS=2 python3 standalone/check.py
python3 experiments/22-private/check.py | cmp - results/22-private/controls.txt
```

PASS on a clean clone. The first command checked 806 exact axiom sets, then replayed the export in Lean and Nanoda with 5,607 declarations. The source checkout remained clean. The [nine new roots](lean.txt#L807-L815) use no axioms for the definitions and numerical control, propositional extensionality for the trace tree, also quotient soundness for the positive branch and arithmetic, and additionally classical choice for the rank step. The preceding run at [6c3a6cb](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/6c3a6cb6179f4d8d975efea3b30c248744d83707) stopped before export. The source scanner rejected the word `admit` in a comment. Only that word changed to `allow` before the clean pass. No change to the scanner.

- Export SHA-256 `77b54c10b6048f1cb8d8cf04fd952e6ad6df28ec1b6df9c9a0c12ea5058857a0`
- Transcript SHA-256 `70e98139e657298143e92a41e6fd5484f11a5cc1bd9095ec6571b66b20bfdc30`

The [direct controls](../../experiments/22-private/check.py) use Python with assertions enabled. They test three explicit assignments on all short inputs and all inclusions. The [repeated private class](../../notes/22-private.md) breaks an intermediate count. It does not violate the theorem. The [coincidences](controls.txt) have no role in the proof of C020. The arithmetic includes [a positive control at 60](../../standalone/PrivateBound.lean#L35). All results here distinguish the two formal implications from the ordinary arguments combining them.

## Clean publication

This receipt concerns the six-page edition. The [eight-page extension](../local-rank.md) supersedes it. Use the pinned paper commit below to reproduce the earlier PDF and ZIP.

[Paper source](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/500309bfabe00042fb541f78214d2ba53dc99812) `500309bfabe00042fb541f78214d2ba53dc99812`. Python 3.12.5, Tectonic 0.17.0 with cached bundle and Poppler. The [instructions](../../research/claims/BUILD.md) include first-time builds. Use a full Git history for the target audit.

```sh
python3 research/render_paper.py --cached C020
python3 results/publication_check.py
python3 scripts/check.py
python3 scripts/reproduce.py --output "$(mktemp -d /tmp/TLCA-22-reproduction.XXXXXXXX)/receipt"
```

In a fresh clone the new PDF rebuilt identically. The [source ZIP](../../research/claims/TLCA22-sources.zip) rebuilt all 15 PDFs and the archive byte for byte with `python3 render_paper.py --cached`. No significant warnings. All six new pages inspected as rendered images. The earlier 14 paper sources and PDFs are byte-identical to [the previous edition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/1c40712125b94a5c6f4afd852bb65106f5b47bab). The publication check with updated README counted 90 pages, 460 external link occurrences, 217 retained targets from the comparison edition and 327 Lean links. It verified all 18 package entries and README paper links. It checks repository targets and line numbers. It does not retest all external sites.

- C020.tex SHA-256 `d5881b57d62ff0033cf127adbf84449e1e543f3aca850ae3b11a6b78c94ef59e`
- C020.pdf SHA-256 `f8c98332a8cb19a8ecc0b4545bb4b90cd31be536d63038417b459455a2c33857`
- Source ZIP SHA-256 `4e7e148cc1f0587feee89b5b093dda0ed56258f5e3ab8a2773a9a2fa2c1d18e1`

The repository reproduction script checks infrastructure. The separate standalone transcript supplies the formal evidence. See [the integration record](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/106) for the exact released commit, checks on a clean checkout, hosted status and public readback.
