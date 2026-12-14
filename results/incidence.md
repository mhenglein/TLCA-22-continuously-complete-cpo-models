# Verification of the omitted pair bound

14 December 2026 · [C026](../research/claims/C026.md) · [A034](../research/approaches/A034.md) · [Independent readings](../reviews/incidence.md) · [Integration and public readback](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/150)

## Proof and arithmetic

I ran the standalone check in a fresh source clone of [b00fb15](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/b00fb15ea2cf0254f757504e7322079a4e310129) with a clean working tree before and after. The proof tree is `efb3f7b89eac5fc572f259bf4f776df97a054e7e`. I used Python 3.12.5, one Lean thread and the official arm64 macOS Lean 4.36.0 release `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [transcript](incidence.txt) records all 940 expected axiom sets. The Lean kernel accepted the export. Nanoda checked 6,494 declarations with no errors. Permitted axioms are propositional extensionality, classical choice and quotient soundness.

The first process found Lean 4.33.1. The version check rejected it. I selected 4.36.0 for the check only. That release reported all three permitted axioms for [identityRow](../standalone/IncidenceCost.lean#L70) and [control](../standalone/IncidenceCost.lean#L186), differing from the two initial expectations made using the older compiler. I corrected both expectations after inspecting the full report. The policy and the Lean declarations stayed unchanged. The clean run above includes these corrections.

Lean reuses [PrivateFree.Table](../standalone/PrivateFree.lean#L11) and proves the [exclusion](../standalone/IncidenceCost.lean#L17), [saturation](../standalone/IncidenceCost.lean#L46) and [endpoint](../standalone/IncidenceCost.lean#L55) implications. The [identity](../standalone/IncidenceCost.lean#L90) tests the saturated case on seven labels. The [comparison](../standalone/IncidenceCost.lean#L169) checks the prices and integer costs at all 25 label counts. [The implication](../standalone/IncidenceCost.lean#L178) requires membership in the cost list and the average budget inequality. The paper proves the global payment, cover selections and the sharper 13–19 window. Neither the full rank-seven bound nor the domain corollary is claimed as an end-to-end Lean proof.

[Exact fractions](incidence_control.py) evaluate the 1,183 comparisons. The script counts actual subsets of colours and reuses the [rank-six selection formulas](omissions_control.py) of C023. This is a check of the calculation, not an independent proof of the selections. The minimum excess above 108 is 4/33. Omitting the subtraction at nine labels gives −2109/5005 for one row. Independent direct evaluation inverts the generators of both [nine-label examples](../research/claims/C026.pdf#page=3), checks monotonicity, properness, every charge and every payment, and distinguishes the two totals. A [separate script](incidence_alignment.py) checks the small failures and the conditional profiles in A034. No solver, randomness or timed search is involved.

| Artifact | SHA-256 |
| --- | --- |
| [IncidenceCost.lean](../standalone/IncidenceCost.lean) | `1ec14af2d0ba6d69b4365632dc42fa523b81d52b0251722a9885c67ae2e6d477` |
| Lean export | `66aea38f3f7dd761b32d1e3761a09068e7035d60789f0ddaedf496ec82c495b9` |
| [Audit and replay](incidence.txt) | `67c9a140b6b76875f06f4b6ef8d2772744b96490d8aaaa1c66d918c1255ec66c` |
| [Calculation](incidence_control.py) | `b0242573aeda9145b2d1d87fcbf2e13209f65889cfe269766e81f2d983cef90d` |
| [Output](incidence_control.txt) | `71dd3c589688e95c2754554091e64fd917bb0bfc8f77bdabe37ae7de9fcdd48e` |
| [Other approaches](incidence_alignment.py) | `3ddb2f16355bfdff95201a9c6f7d57ae5f4c17c3b2d557d48709d522beda0e4d` |
| [Profile checks](incidence_alignment.txt) | `92851ef0289a0981479ce3f313b2646a4ad861ff56af1fbfd75b3a4d78909900` |

## Article and package

The [first seven-page draft](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/4942be9fa85b565cbe76c557c75251dc5c4e406f) adds one result to the [previous edition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/c374024115a9a43785ebfe62a1359918b73d4c59/research/claims). A full clean build with Tectonic 0.17.0 produced the same 21 PDFs and the same archive, without warnings. The [reviewed revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/84c61f78625a6ffabc13fc14574f5a63a3469a27) only changes C026 and the source archive. A second clean build of that paper retained its 21 link targets, matched the revised bytes and reproduced the source archive. The archive adds C026.tex and preserves all 23 earlier entries byte for byte. Building C026 again from its extracted package gave identical PDF bytes. I rendered all seven pages of both versions and inspected the examples on page 3, local table and projection on page 4, second count on page 5, comparison and verification on page 6, and the title, assumptions, definitions and references. The first layout had one overflow in the denominator paragraph. The display fixes it. No earlier PDF or TeX changed.

[Publication checks](publication_check.py) found 137 A4 pages across 21 papers, 590 distinct targets counted per paper including 217 retained from the audit baseline, 398 Lean targets, all 24 package inputs and all README paper links. C026 contributes 21 targets including 12 in Lean.

| Artifact | SHA-256 |
| --- | --- |
| [C026.tex](../research/claims/C026.tex) | `9edce267d9ffdda73b9af3a609139f744dc45de53c51fa71f4c3ad29ef79266f` |
| [C026.pdf](../research/claims/C026.pdf) | `d89b52dd23d5c9c010617356d07f9db724c59bee4b2e9a0f82494dce9d086825` |
| [Source archive](../research/claims/TLCA22-sources.zip) | `349ca4904c7c4bfaa6d3532394a819fb12b3946be57f6d2fca1117f71a3993ff` |

## Reproduction

Use a clean full clone with Python 3.11 or later, Lean 4.36.0 with its tools on PATH, Poppler and Tectonic 0.17.0. Omit `--cached` on the first run if necessary. The last step checks project infrastructure separately from the mathematics.

```sh
out="$(mktemp -d /tmp/TLCA-22-incidence.XXXXXXXX)"
LEAN_NUM_THREADS=1 python3 standalone/check.py
python3 -B results/incidence_control.py > "$out/control"
cmp "$out/control" results/incidence_control.txt
python3 -B results/incidence_alignment.py > "$out/alignment"
cmp "$out/alignment" results/incidence_alignment.txt
python3 research/render_paper.py --cached --output "$out/papers"
cmp "$out/papers/C026.pdf" research/claims/C026.pdf
cmp "$out/papers/TLCA22-sources.zip" research/claims/TLCA22-sources.zip
unzip -q "$out/papers/TLCA22-sources.zip" -d "$out/src"
python3 "$out/src/render_paper.py" --cached C026 --output "$out/zip"
cmp "$out/zip/C026.pdf" research/claims/C026.pdf
python3 results/publication_check.py
python3 scripts/reproduce.py --output "$out/receipt"
```
