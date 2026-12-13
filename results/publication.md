# Editable papers

This receipt covers the first five papers at A015. For the current edition use the [build instructions](../research/claims/BUILD.md) and [edition checks](journal.md).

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

## Verified edition

The clean source commit is [36c6e91](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/36c6e91920b284554e8a72eaa5f4b1d859fce76f), with claims tree `566c1866a0b797ec94cb062c64300243ee821972`. Python 3.12.5, Tectonic 0.17.0, the locally cached bundle and DejaVu 2.37 produced byte-identical files on both builds. Other engine, bundle or font versions can change PDF bytes. The comparison script checked all 21 page bodies, 126 link targets counted across the five papers and 110 pinned Lean references.

| Paper | Pages | PDF SHA-256 |
| --- | ---: | --- |
| TLCA22 | 7 | `60f81817c5f3ddd0095b1d720b260c49f5e4b63f08967c4d0618aed523c814a2` |
| C007 | 3 | `2bd3461870ad61dc767119f038627d664165f6eff5036b9896b4816f56a9c49d` |
| C008 | 4 | `765fadb4a9bd797ebcda077fc3e997d84f45675ce43987dc00c77d3034740f19` |
| C009 | 4 | `b1a40f827f9d68f031c729539d6f9a5f24e76942b4e4d6e201c6398840aef21a` |
| C010 | 3 | `8e7b181ea10a9b7837012697db24c0242c0a690b27bfdc63c43c8170e8422817` |

Verified public default branch main at that commit. All 20 changed blob identifiers agreed with the locally computed Git hashes. All ten direct README links had a corresponding source or PDF in the remote tree. [Research checks](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/actions/runs/49116884656) passed. The infrastructure receipt has no scheduled experiments and the optional formal target did not run. The unchanged proof tree retains the [earlier replay](finite.md). [Publication review](../reviews/publication.md).
