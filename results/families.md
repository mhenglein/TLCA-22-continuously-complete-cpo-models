# Checking the finite characterization

13 December 2026 · [Article](../research/claims/C018.pdf) · [Statement and scope](../research/claims/C018.md) · [Readings](../reviews/families.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/87)

## The proof

A clean clone of [c67f9f2a2920c61bea7568fa31316e12418cd50e](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/c67f9f2a2920c61bea7568fa31316e12418cd50e) was clean before and after checking. Standalone tree `8f7748e2221da4c1e19861bcc5c2bddbf5823f12`. Local Python 3.12.5, Lean 4.36.0 arm64 macOS (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). Use Python 3.11 or later and the pinned Lean release with its binaries.

```sh
unset LEAN_PATH
LEAN_NUM_THREADS=2 python3 standalone/check.py
python3 -B results/family_control.py | cmp - results/family_control.txt
```

PASS. The [transcript](families.txt) covers 129 proof modules plus the audit. Of the [143 new exact checks](families.txt#L648-L790), one needs no axioms, 33 need propositional extensionality and quotient soundness, and 109 also need classical choice. The complete audit at this revision contains 789 declarations. The default kernel accepted the export. Nanoda checked 5,497 declarations without errors. Export SHA-256 `d873356ab9059a24b685c1dfbb5675d32eac7d734ad4f96e923fbb03f6a6ca41`. Transcript SHA-256 `9f99b6005cbe320d04eea1a43c2ed259b0ad273886a45c8bbc062fe265afaf1c`.

The proof establishes extraction in every universe and a concrete, nontrivial small model realizing each minimum, including the whole finite threshold. Section 4 of the article is ordinary mathematics. It gives an effective finite criterion, not an implemented solver for all ranks.

## Controls

The [direct checker](family_control.py) enumerates all assignments on two and three labels. An independent check enumerates sets of permissible outputs in increasing order, filling faces in decreasing size. [Results](family_control.txt) agree on all nine labelled families. Eight give three and one gives seven. For every minimizer we test intersection with a minimal uncovered set, extension back by the deleted labels, nonempty and padded ranges and transfer on the singleton tuple. On these ground products we check all bounded tuples. There are also negative controls for arbitrary label deletion, stronger tuple requirements and joins without a common upper map. No bounded test is used as the general proof.

Script SHA-256 `eebbec414857394af1efca55b55dc87eef6a5a54d90624d33f7eafb59db6440a`. Output SHA-256 `3dd9781f211e3d7b8e54c67bdf3dfd217d4a2494658d61e49504274ce24caf0d`.

## The article

```sh
python3 research/render_paper.py
python3 results/publication_check.py
```

The paper build used Tectonic 0.17.0 with its cached bundle. The link check needs Poppler and full Git history. [The first reviewed revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/e7be60f38001c65f3813c8864cfc321efb4cf84d) reproduced all thirteen PDFs and the archive byte for byte from a clean clone and a separate source ZIP extraction. We read all eight rendered pages of the new paper. The other twelve papers were unchanged from [the preceding release](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/520a01f75f56f73fab1ef1416e8e81615e386f29). The local link pass checked 77 pages, 418 destinations counted by article, 217 retained baseline destinations, 303 pinned Lean links and 16 packaged source files.

The [follow-up text](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/f13922ff75cc8fff629d27e8f9fdf35056fc200c) clarifies the two restrictions in Section 4. A clean source clone and a separate package extraction rebuilt the revised article byte for byte. The first six rendered pages were pixel-identical, pages 7 and 8 were inspected again, and all 36 destinations were retained. The other sources and PDFs matched the earlier clean build. No missing glyphs, undefined references, unresolved citations or layout warnings. This receipt concerns the C018 edition, before adding any independent finite-table work.

| File | SHA-256 |
| --- | --- |
| C018.tex | `d8853f05c48128020ca6d447890aa57ffbe546b76f1a14a1389a782e9fa59480` |
| C018.pdf | `90bcc7d15e023337ce449e0d949882091045f64a95ab05f11040724971cdd6fd` |
| TLCA22-sources.zip | `a5558e1ec0b701e90d1b5b9509d2fa877843d44f77289290aebfeb191ee015a5` |

The template reproduction is an infrastructure check only. See the [release record](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/87) for the integrated revision and hosted checks.
