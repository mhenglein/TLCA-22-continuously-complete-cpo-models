# Editable papers

13 December 2026 · [A015](../research/approaches/A015.md) · [Issue 38](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/38) · [Papers](../README.md)

The five self-contained LaTeX texts share [tlca22.sty](../research/claims/tlca22.sty). Each includes all paragraphs, displayed calculations and inline references. There is no separate bibliography database or external figure. The PDF files stay at their original paths. The earlier Markdown claim records remain readable. Earlier build commands and PDF hashes in historical receipts refer to their original revisions.

## Build

Install Python 3.11+, Tectonic 0.17.0 with its standard bundle, Poppler and DejaVu 2.37. Pass the directory containing DejaVuSans.ttf, DejaVuSans-Bold.ttf, DejaVuSerif.ttf, DejaVuSerif-Bold.ttf and DejaVuSansMono.ttf. From the repository root run

```sh
python3 research/render_paper.py /usr/share/fonts/truetype/dejavu
python3 results/publication_check.py
```

Use your local font path. The first command compiles in a temporary directory, one paper at a time, with a 120-second bound on each engine call. It sets SOURCE_DATE_EPOCH, rejects missing characters and overflowing boxes, checks page counts and copies completed PDFs into research/claims. Add `--output DIR` for a separate destination. Add `--cached` to require a cached bundle. Each TeX file can also be edited and compiled directly with the style file and fonts available.

The second command uses Git history and Poppler. It compares the body on every page to [the preceding edition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/5a8b5fbfd438d17d76e674c894dffcc57027df50/research/claims), ignoring whitespace and expanding Latin ligatures. It checks the distinct destinations within each PDF and resolves Lean links against pinned Git blobs. It does not check mathematical truth or require an external link to stay online. Run it for this edition in a full checkout. Later changes to mathematical content need their own comparison.

## Scope

The main paper records the prior solution on page 1 and gives an independent proof. C007 through C009 present successively stronger model examples. C010 checks a three-to-six implication and a rigidity consequence. Its seven-point example tests only the counting argument. The [plan](../research/PLAN.md) identifies later hypotheses. This publication changes no Lean file, accepted claim or problem statement.
