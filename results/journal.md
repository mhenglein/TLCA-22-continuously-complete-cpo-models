# Academic edition of the TLCA 22 papers

13 December 2026 · [A020](../research/approaches/A020.md) · [Earlier edition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/ab08ce8f19b48e8717c2b56ec6e18fc4e8092dad/research/claims) · [Article comparisons](../reviews/journal.md) · [Integration log](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/65)

## What changed

The eight previous TeX articles now use semantic LaTeX with ordinary page flow. [C014](../research/claims/C014.pdf) and [C015](../research/claims/C015.pdf) are new. Each paper has an inline bibliography, a dedicated verification section and an editable source beside its PDF. The [reading list](../README.md#papers) links every pair. The [archive](../research/claims/TLCA22-sources.zip) includes the ten TeX files, [shared style](../research/claims/tlca22.sty), [build instructions](../research/claims/BUILD.md) and [builder](../research/render_paper.py). It needs no repository checkout. The Lean development is separate.

## Local article checks

The build used Python 3.12.5 and Tectonic 0.17.0 with its cached standard bundle. The engine runs sequentially, for at most 120 seconds per paper. No missing characters, overfull boxes, unresolved references, undefined citations or significant warnings remained. Poppler 26.11.0 rendered every page. The integrator inspected the pages, including revised proofs, tables, equation groups, line breaks, references and page transitions. A single bibliography entry stranded at the end of C012 prompted a shorter proof guide and another inspection.

Run these commands at the repository root with a full Git history, Python 3.11 or later, Tectonic and Poppler. Omit `--cached` on the first build if resources are missing.

```sh
python3 research/render_paper.py --cached --output /tmp/TLCA-22-articles
python3 results/publication_check.py
```

The [audit](publication_check.py) checks the committed files. It tests A4 dimensions, nonempty pages, horizontal text bounds and embedded fonts, including Latin Modern. It also checks every earlier PDF destination, the new direct Lean links against the pinned Git revisions and lines, all README article links, and each ZIP member against its source. Counts use distinct URL destinations per article. Internal section and citation references are checked by LaTeX. The mathematical meaning of the links requires separate reading.

```text
C007  pages 5  links 30  retained 25  Lean 21
C008  pages 5  links 37  retained 32  Lean 27
C009  pages 5  links 28  retained 24  Lean 21
C010  pages 4  links 20  retained 16  Lean 14
C011  pages 5  links 32  retained 24  Lean 20
C012  pages 7  links 48  retained 36  Lean 37
C013  pages 8  links 46  retained 31  Lean 30
C014  pages 6  links 32  retained 0  Lean 24
C015  pages 3  links 23  retained 0  Lean 19
TLCA22  pages 9  links 35  retained 29  Lean 28
Totals (pages, links, retained, Lean) (57, 331, 217, 241)
```

A separate HTTP check followed the 17 distinct external destinations after removing page fragments. Sixteen returned 200 or 206. The [LICS DOI](https://doi.org/10.1109/LICS.2009.22) returned 202. [Crossref](https://api.crossref.org/works/10.1109/LICS.2009.22) confirmed the DOI, title and pages 91–100. This check does not establish access to the publisher's full text. The [source notes](../sources/README.md) identify the theorem references.

## SHA-256 of the reading copies and standalone package

```text
6b0fd2ab9aadc1fd520485e5d143d8392c7c9805b04b4b54a35fbb74bc714c0c  C007.pdf
afd3fa5f91204ea1c2e596a96face0b55b5b7bf559b2b399a7108faeef55b963  C008.pdf
d5f4400c126cf36c9970ab4af0c25db8c811d2e7e930930a720fd98cba49221b  C009.pdf
528a906e1ccb47f93502225c2621d108caea111b5b627302ded9186322abab29  C010.pdf
680281089e5dda1c58916ae1b8bf92cc7bff7763a43a4b2f94433532963ba00d  C011.pdf
e71e88e02245afe5fd07b16bf5360ebb2bc41bbc36ac70f70aa45b384696c9c9  C012.pdf
94dd269e05eb068abc9e62efafb1f7304bc6048888e12b366e1bb8e0f249be56  C013.pdf
67240ec18d2200fbf4c7f6371d7bfcf6f35f9cc9c62f8ef2fed5e72c7a86039f  C014.pdf
bcea0328d74833fb74e398f4c363a97bc557ff27d3212d8432c6e4d93c65d393  C015.pdf
6fa935f1a40b39f00c7b22d5a073e0aa67f6a154ae139702cecf45f3eb6c61b7  TLCA22.pdf
73ad916338f51b065ad4da58cc52581be7378c4fd5b23e09dd9ac598dbccfb35  TLCA22-sources.zip
```

## Clean checkout and public verification

The reviewed articles and both new proofs reached public main by fast-forward at [ac2269aeeed9598bded31c296d1ef0fd5da63bfb](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/ac2269aeeed9598bded31c296d1ef0fd5da63bfb). In a clean single-branch clone of that revision we ran the following commands with fresh output paths.

```sh
python3 scripts/reproduce.py --output "$OUT/reproduction"
python3 research/render_paper.py --cached --output "$OUT/clean"
python3 -m zipfile -e research/claims/TLCA22-sources.zip "$OUT/unpacked"
python3 "$OUT/unpacked/render_paper.py" --cached --output "$OUT/package"
for path in research/claims/*.pdf research/claims/TLCA22-sources.zip
do
  cmp "$path" "$OUT/clean/$(basename "$path")"
  cmp "$path" "$OUT/package/$(basename "$path")"
done
python3 results/publication_check.py
```

Both builds reproduced all ten PDFs and the ZIP byte for byte. The audit above gave the same counts. The checkout stayed clean. The infrastructure check passed 31 tests. The template experiment suite and optional formal smoke test were NOT RUN. The separate [standalone GitHub run](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/actions/runs/49147758346) passed 574 exact axiom checks and both kernels, including 4,879 declarations in Nanoda. The [GitHub infrastructure run](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/actions/runs/49147758342) passed too.

The GitHub API confirmed a public repository with default branch `main` at this revision. All 273 Git blobs matched the untruncated recursive tree. A separate contents read matched the README, ten TeX files, ten PDFs, style, builder, build instructions and ZIP byte for byte. All 60 local README link occurrences resolved in that tree. The revision was checked again after the reads. No external publication took place.

The previous main and all six scoped branch tips were ancestors of this revision. Their seven working trees were clean. No pull request was outstanding. All branches and working trees were retained. The editorial work and the completed proof tasks release their paths. Open research questions remain under the two issues below. For the final record-only revision and issue readback see [issue 65](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/65).

## Scope

The [proof transcript and exact axiom audit](spectrum.md) concern the unchanged standalone proof tree `6ca4b58ad456eee52d7ad68a2128d510fc0dfe69`. The papers separate those results from examples, ordinary deductions and open questions. The finite classification beyond 31 remains open. See [issue 57](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/57) and [issue 58](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/58). The [integration log](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/65) records the exact public commits and GitHub workflow status.
