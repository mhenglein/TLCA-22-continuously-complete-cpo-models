# Checks of the upward selector obstruction

14 December 2026 · [C024](../research/claims/C024.md) · [A031](../research/approaches/A031.md) · [Readings](../reviews/selector.md) · [Scope and release](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/134)

## Lean and direct computation

A fresh clean clone of [812ed30](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/812ed30f57bcf0f12a00f7b59651cee2766d0c11) with standalone tree `ea40f1862975ddcf8f805c053119f071d437142a` ran `python3 standalone/check.py` with Python 3.12.5 and Lean 4.36.0 on arm64 macOS. [Transcript](selector.txt). PASS for 888 exact axiom sets. The Lean default kernel and Nanoda accepted the same export, with 6,379 declarations checked. The permitted axioms are propositional extensionality, classical choice and quotient soundness. The new formal source imports Std only. No external solver or compiled decision shortcut.

| Input or output | SHA-256 |
| --- | --- |
| [UpwardSelector.lean](../standalone/UpwardSelector.lean) | `ff4831b9c7f479be26e7d03c867b2c128f55f91f9ae269bd1ce44f02dfbb6769` |
| Export | `345d8e83754d9da5c442b4502ff2e86bc8fdfb943137b114169990d3b2035ef2` |
| [Transcript](selector.txt) | `bba35e2bf5fb1de9360bf1e6ae87ad62b3559c528ac54c74d251faa0cc77873e` |
| [Direct check](selector_control.py) | `079441d67852a8abf9f6a55072681dea6cdbb8038f295cead8d553fe83ed976a` |
| [Output](selector_control.txt) | `a80f0a8276ecd57272771b9e7979733aeb373a31c0a3ce0111ecab86c09c0fcc` |

The [control revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/290eb57b36040420017d32ca021e4f644bab89f3) implements the ordinary set rules. It enumerates all 65,536 families on the four ordinary labels and retains exactly the 168 upward families. At each state a candidate must be injective there and at all larger states. The program finds simultaneous maximizers by checking nesting. It inspects 4,096 inputs, 24,576 one-label inclusions and all ten-label trace tests. The [eight colour checks](../standalone/UpwardSelector.lean#L63) in Lean instead force collisions at particular supersets. Matching extensions are checked separately. The proofs for products, the change at small inputs and general inequalities are on paper.

One early assertion treated the unmodified map as empty through size two. It keeps any singleton auxiliary input, for instance {4}. The [control](selector_control.py) checks this and limits that assertion to ordinary inputs. The paper resets through size 2r only in the separate normalized construction for r≥1. The [added test](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/fd615cbde10d38d5a602a0aed3df32387f76930b) checks r=1 directly. The two control hashes include that change. The Lean base statement already uses the unmodified map.

## Reproduce

Use Python 3.11+, Lean 4.36.0 with its bundled tools, Tectonic 0.17.0, Poppler and a full checkout. Omit `--cached` if the standard TeX bundle is missing. The last command tests repository infrastructure in a clean clone. It does not run the standalone proof checker.

```sh
out="$(mktemp -d /tmp/TLCA-22-selector.XXXXXXXX)"
python3 standalone/check.py
python3 results/selector_control.py > "$out/check.txt"
cmp "$out/check.txt" results/selector_control.txt
python3 research/render_paper.py --cached C024 --output "$out"
cmp "$out/C024.pdf" research/claims/C024.pdf
unzip -q research/claims/TLCA22-sources.zip -d "$out/src"
python3 "$out/src/render_paper.py" --cached C024 --output "$out/rebuilt"
cmp "$out/rebuilt/C024.pdf" research/claims/C024.pdf
python3 results/publication_check.py
python3 scripts/reproduce.py --output "$out/reproduction"
```

## Supplementary matching test

The [ratio calculation](../research/approaches/A031.md#how-close-is-matching-on-these-maps) uses a [separate program](selector_ratio.py). Run `python3 results/selector_ratio.py` beside the preceding Python checks. Its [results](selector_ratio.txt) verify flows of 77,824 and 176,128 units with exact integer capacities. This check concerns two specific maps and is outside the article's Lean audit. The two SHA-256 digests are `d66058a5159cbe6bc0ca9c77ca54e172460df65be5e1fa5a3c469b6f56c3416c` for the program and `b7747ae52e928eb1ef036c53c3a6fca2da5f33ee1c7dd296973c21c8a2405cee` for its output.

## Paper and package

The [first paper](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/cbf38cdbd73d778bd69805aa60e2cab38c1e4562) treated the reset only on products of at least two blocks. The [next version](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/cf307d9bf8a5a9d9b6dbb3329cced265881fdc8f) gives the argument on the region with at least two ordinary labels per block for every r≥1. It adds the single-copy check and a reference for Harris's inequality. The [corrected paper](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/4c89fad4e8ec6cad6fb1f5ef584087a3947f0bb8) handles a block consisting of the two auxiliary labels in G and gives the depth recurrence on restricted families. The absence of a free (10r−1)-set requires r≥2. The [clarification](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/4725ce36fb2dc20120b272df3103b1fe14d71f48) explains the pair exclusions in states 0 and GA, and defines the complementary assignment on the whole cube. The [last wording change](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/91847833dbacb9b20ed105734e5e719526a80539) states explicitly that the old output on the relevant part of the first nonempty layer is already a singleton. All 21 original link targets and both added links remain.

The corrected six pages were rendered and inspected. The table and simultaneous maximizers on page 3, normalized construction on page 4, adaptive recurrence and free-set threshold on page 5, references and verification links on page 6 were checked against the text. All pages except page 4 matched the preceding revision pixel for pixel. Page 4 was re-inspected after the last wording change. Clean source and the expanded archive both built the same PDF bytes without warnings using Tectonic 0.17.0. The eighteen earlier articles and their sources are unchanged. The original 21 archive entries are byte-identical and C024.tex is the one addition.

The [publication audit](publication_check.py) checked 19 papers, 124 A4 pages, 547 link targets counted by paper, 217 retained from its baseline, 373 Lean links, 22 archive files and all README paper links. This verifies local and revision-pinned destinations. It does not test the continuing availability of every external site.

| File | SHA-256 |
| --- | --- |
| [C024.tex](../research/claims/C024.tex) | `4afa4df89b21601dc4e18899c3bf6dc5237f0ade7b924f460d949329db1f1d2c` |
| [C024.pdf](../research/claims/C024.pdf) | `56c9b9d266600dda527b7faf7b020da003b40fa75515daf1cb9cdadbfea2c0e5` |
| [TLCA22-sources.zip](../research/claims/TLCA22-sources.zip) | `dc22323204f07f997bab9712db9100ad191886c8eea94c3f8940ce0c0fa181d5` |

See [issue 134](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/134) for the integration SHA, clean reproduction, remote files and separate CI readback. The pinned proof tree identifies the checked Lean inputs independently of documentation commits.
