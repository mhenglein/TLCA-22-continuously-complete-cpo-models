# Verification of the projection and rank-seven count

14 December 2026 · [A030](../research/approaches/A030.md) · [C023](../research/claims/C023.md) · [Issue 123](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/123) · [Independent readings](../reviews/omissions.md)

## Formal scope

[Proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/6a13818d1dd4b82e6df53b781968f18c15ca3b07) · Standalone Git tree `f9f546ac2eec882a8c0a096e46f6563c825df6fa` · [Full audit](omissions.txt)

The projection uses [the same table definition](../standalone/PrivateFree.lean#L10) as the earlier free-set proof. Short lists can repeat labels. Monotonicity by membership makes the value independent of order and repetitions when both lists are short. [FibreBound](../standalone/FibreBound.lean) chooses a partition from a cover, injects incomplete parts into missing labels, lowers the rank and proves exact singleton values given private labels. The choice of cover and existence of private labels for a minimum cover are paper arguments.

[OmissionCost](../standalone/OmissionCost.lean) checks the numerical comparison for each listed weight. It rounds down in millionths. In particular at nine labels the residual after the fixed payment is a positive fraction or zero. It uses one division after combining the rational terms. [The final implication](../standalone/OmissionCost.lean#L73) takes membership in the list and a budget inequality at one label explicitly. The selection of positions, the nine-label obstruction and the full conclusion remain mathematical proofs in the article. The end-to-end formal implication reaches [R(31) ⇒ R(56)](../standalone/EndpointBound.lean#L68).

From a fresh clean clone of the proof revision, with Lean 4.36.0 (611c117, arm64 macOS), one Lean thread, the standard library and Python 3.12, run

```sh
LEAN_NUM_THREADS=1 python3 standalone/check.py
```

PASS. The build used warnings as errors and verified 855 exact axiom sets. The Lean default kernel and Nanoda accepted the same export. Nanoda checked 6,187 declarations. Allowed axioms are propositional extensionality, classical choice and quotient soundness. The 22 new audit entries are at the end of the transcript. Export SHA-256 `a3eeadda10ef7cb6037add51cf2950c594ab585134dd0f812b301f6b4fb29e51`. Transcript SHA-256 `f43e7c6e8dd1f2b11e0d508d3cb5b30ad402b681e53de8b0425539816a6aaeb9`.

## Exact and negative controls

```sh
python3 results/omissions_control.py
python3 results/chain_control.py
```

- [Rank-seven calculation](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/6a13818d1dd4b82e6df53b781968f18c15ca3b07/results/omissions_control.py) · [Output](omissions_control.txt). The script enumerates subsets of colours and counts omitted distinguished colours directly. It computes each weight as a fraction. In a separate comparison, the 1,183 integers evaluated from Lean’s list, in list order, were each no larger than the exact value times one million and differed by less than 500 units. The smallest exact excess over 107 is 15/143. Omitting the six-cover gain fails at 14 labels. On nine labels direct enumeration with two disjoint four-sets and one cross block allows at most four blocks through the ninth. Three disjoint directed triangles give a genuine assignment with no free five-set and 105 middle values.
- [Repair](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/6a13818d1dd4b82e6df53b781968f18c15ca3b07). The [first comparison](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/743ea06a2f2cff5f7e7012dd1798a9569743e384) used the fixed-value cost in one varying case. At m=16, r=9, the ratio g₄/g₃ is 13/5, so two smaller payments can cost less. The repaired list uses the minimum of both. Both builds passed their own numerical tests. Only the corrected version supplies this receipt and the paper references. The comparison of all rows and fresh replay were made after the change.
- [Path checks](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/c023ea84dd69883700ee67a43cdd798632f11456/results/chain_control.py) · [Output](chain_control.txt). These include exact stopping probabilities, two failed path estimates, three-label controls for entropy and restricted faces, and all monotone contractions through four labels. The first scratch test wrongly treated an extension by a member of D as implying its value lies in D. The control distinguishes the two probabilities. The proof of the cover version uses partners outside the current input, including those already in its output. The [extended controls](chain_control.py) also check two upper-family tests and the block criterion from [issue 130](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/130). The fixed finite experiments have no solver or random seed. They are separate from the positive bound in C023.

## Publication checks

[First manuscript](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/ff48d96d2ba2564f767b6a9672cce152b30d2074) · [Clarified edition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/ce0afa7ee7411bb0a873a65bc93651943af5c2b4) · [Preceding seventeen papers](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/8cec54b23bdc70e1486af0f2bb5b172508e709b3)

The revision explains formal coatoms, the endpoint argument, the use of two-colour rows, new partner choices and the fresh cover. It distinguishes the arithmetic check from its application at a label of at most average weight. The first draft’s 20 distinct link targets remain. All nine revised pages were rendered and inspected, including the table split across the argument on pages 3–4, the two cover arguments on pages 6–7, the final comparison on page 8 and the references on page 9.

A clean clone at the article revision and an independent build from the expanded package gave byte-identical PDFs with Tectonic 0.17.0 and no warnings. The seventeen previous TeX and PDF pairs are unchanged. Every file of the preceding package is present byte for byte. The [publication audit](publication_check.py) checked 18 papers, 118 A4 pages, 524 link targets counted by paper, 217 retained against its baseline, 362 Lean targets, all 21 source package entries and README paper links.

| File | SHA-256 |
| --- | --- |
| C023.tex | `4365445c5d5bf09a82bd7e9476dc12d9627798f8f64ab6eb0cab7290f6530c80` |
| C023.pdf | `ee3dbe7ed5b4d2631fd038ed82b47f532da85725b18685ebaa35c2658dbbbaf5` |
| TLCA22-sources.zip | `bdd0797a86eda7db8965843154c13df1a2238f1aa18e718ae662186a20afe0f1` |

Run from a clean checkout with full Git history, Poppler and the TeX bundle cached. Omit `--cached` on a first build.

```sh
out="$(mktemp -d /tmp/TLCA-22-omissions.XXXXXXXX)"
python3 research/render_paper.py --cached C023 --output "$out"
cmp research/claims/C023.pdf "$out/C023.pdf"
python3 results/publication_check.py
python3 scripts/reproduce.py --output "$out/receipt"
```

The last command checks project infrastructure. Proof replay and the mathematical controls are separate. [Issue 123](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/123) carries the exact integration revision, clean reproduction, remote checks and any later corrections.
