# Verification of the interval examples

14 December 2026 · [C025](../research/claims/C025.md) · [A032](../research/approaches/A032.md) · [Readers](../reviews/overlap.md) · [Integration and readback](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/141)

## Proof scope

A fresh clean source checkout at [97b5a00](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/97b5a00f406cbd18f90c8e307a06c4434c43b93c) ran `python3 standalone/check.py` on arm64 macOS with Python 3.12.5 and Lean 4.36.0, one Lean thread. The standalone tree is `f1d95037f987b7fe827a04440dbd05387db5aad8`. PASS for 918 exact axiom sets, including 30 new entries. Lean's default kernel accepted the export and Nanoda checked 6,462 declarations with no errors. The [source](../standalone/IntervalCode.lean) imports Std. Permitted axioms are propositional extensionality, classical choice and quotient soundness. Neither bounded search nor an external solver enters the proof.

[Survival](../standalone/IntervalCode.lean#L204) and [failure with excess tags](../standalone/IntervalCode.lean#L281) are separate results. [Traces](../standalone/IntervalCode.lean#L300) quantifies over arbitrary predicates off one symbol. [Packing](../standalone/IntervalCode.lean#L268) applies to every pairwise disjoint list. The [instance](../standalone/IntervalCode.lean#L319) checks the strict threshold at 256. Finite cardinality conversions, asymptotics, the sharper numerical comparison, the two comparisons with ordinary tournament codes, depth, the later boundary conditions and the point-cover equivalence are on paper.

| Input or output | SHA-256 |
| --- | --- |
| [IntervalCode.lean](../standalone/IntervalCode.lean) | `c3d4d6222f53585aa8064438b0d84bb04637b7d8f8d71429ef77065eb96d0e37` |
| Export | `36e9dc223c2f1415fa4598b9089b4742ec9dc36ee2ef0a2883b7bb4d42d4629e` |
| [Transcript](overlap.txt) | `dca652a38edc85d3a807b716a58f0a7d99e58f654512855d8248af3485d894a7` |
| [Direct check](overlap_control.py) | `e2dfaf6ed586017535911b4e245961d3b9af05dd64c2df9a832995cf0f9a349b` |
| [Output](overlap_control.txt) | `b0be2e19a32884de6bbfc845878838467d272c52ede495803e1060477531d8af` |

The [control](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/0f675615dec9edeb80acf26ede368d80ccb89736) checks the input and output rule directly. On nine labels it intersects actual intervals for all pairs of inputs and enumerates disjoint families among the minimal intervals. At rank three it evaluates all 11,936 short omissions of the 154-label example, tests the 64 observation patterns separately, and rules out a forced third question by incompatible branch requirements. The third test compares 1,880 pairs of ternary words with the actual survival rule. The last evaluates the rank-256 bound. These positive and negative controls have fixed finite ranges, no random seed and no timeout. There is no claim of exhausting maps of arbitrary rank.

## Reproduce

Use Python 3.11+, Lean 4.36.0 with its bundled tools, Tectonic 0.17.0, Poppler and a full checkout. Omit `--cached` for a first build if the TeX bundle is missing. The last command checks repository infrastructure in a fresh clone. The proof check is separate.

```sh
out="$(mktemp -d /tmp/TLCA-22-overlap.XXXXXXXX)"
python3 standalone/check.py
python3 results/overlap_control.py > "$out/check.txt"
cmp "$out/check.txt" results/overlap_control.txt
python3 research/render_paper.py --cached C025 --output "$out"
cmp "$out/C025.pdf" research/claims/C025.pdf
unzip -q research/claims/TLCA22-sources.zip -d "$out/src"
python3 "$out/src/render_paper.py" --cached C025 --output "$out/rebuilt"
cmp "$out/rebuilt/C025.pdf" research/claims/C025.pdf
python3 results/publication_check.py
python3 scripts/reproduce.py --output "$out/reproduction"
```

## Paper and package

The [initial manuscript](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/7b6a214993e6cebfab5d1fe086754b06119b2eb5) had five pages. The [six-page article](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/6e325d99709190b742ad602b49cf5619d53cf86a) adds a counterexample to reversing the comparison lemma and the construction preserving the boundary conditions. The point-cover equivalence is now Proposition 6.1. The initial draft and the revised article were rendered and inspected, including the tag comparison, the recurrence, the proof across pages 3–4 and the change of rank across pages 4–5. All original 21 link targets remain. The boundary argument adds a link to C020. An early local build lacked a cached font for a nested exponent. The equivalent notation k^O(log k) builds offline.

The [formal clarification](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/d9e060190cf96e74f3596a7e78733beb7eb6b552) and [reviewed changes](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/69cc4853ecabb094acc8feaff2deccf3fb395429) specify the columns, omissions, direct numerical bound and all three rules changing the product map. A draft had one isolated reference and a line containing a command then overflowed. Both were fixed by editing the wording. All six final pages were inspected again.

The clean committed source and the expanded archive both built the same PDF bytes without warnings. The nineteen earlier articles and all 22 earlier source entries are unchanged. The [publication check](publication_check.py) verified 20 papers, 130 A4 pages, 569 link targets counted by article, 217 retained from its historical baseline, 386 Lean links, 23 archive entries and all README paper links. This includes local and revision-pinned checks. It does not certify the ongoing availability of every external site.

| File | SHA-256 |
| --- | --- |
| [C025.tex](../research/claims/C025.tex) | `098b70b08a095d2b8a486e5b6a3948b492898a60ab9f13376e086325d2efcc9b` |
| [C025.pdf](../research/claims/C025.pdf) | `ae2fd92dae99467103812ae6ad1e219eff74c7c655020bb4282fb5534bbad8b9` |
| [TLCA22-sources.zip](../research/claims/TLCA22-sources.zip) | `bce6a9ae594b3b697598addbc4ac0155e46555e9d782fe905668bee5668b5304` |

[Issue 141](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/141) records the main SHA, clean reproduction and the separate public and CI readbacks.
