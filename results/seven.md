# A model with first missing size seven

13 December 2026 · [C012](../research/claims/C012.pdf) · [Approach](../research/approaches/A016.md) · [Issue and readback](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/43) · [Internal reviews](../reviews/seven.md)

## Exact proof

[Clean proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/a750c30cbe350fba7051405ad83129f5569c3802/standalone) · tree `75b35fa67209f3c55424c73b32934ece53528b3f` · [Transcript](seven.txt)

From a clean clone of `a750c30cbe350fba7051405ad83129f5569c3802`, using Python 3.12.5 and Lean 4.36.0 on arm64 macOS with LEAN_NUM_THREADS=2, run

```sh
python3 standalone/check.py
python3 results/seven_control.py
```

The standalone checker builds in an empty directory, checks every source against the import order, rejects proof escapes and audits all 294 exact root axiom sets. The 108 added roots include the actual finite witnesses and the final theorem. The exported proof had SHA-256 `542eed5312cf65eddc1d483a6e5ec3800c318cac1663f59391578dc9c900656b`. Lean accepted the export. Nanoda checked 3,983 declarations with no errors. The checkout remained clean. The permitted logical foundations are propositional extensionality, classical choice and quotient soundness. Both the final separation and the surjectivity theorem use exactly these three. The [precise statement](../standalone/SevenResult.lean#L48) has no parameter requiring that an example exist. The [instantiation](../standalone/Seven.lean#L34) constructs the stage, witnesses and interpretation.

## Controls

The [Python check](seven_control.py) uses only standard-library sets, tuples and masks. [Recorded output](seven_control.txt). It enumerates all 1,331 ordered ground triples. There are 329, 335 and 341 allowed triples respectively. For each test it also checks the 4,096 possible sets of label occurrences in the three positions. All inclusion-minimal failures contain three occurrences. It verifies the cropped relabelling for all 576 ordered source-target choices on three distinct labels. Of these 360 respect all tests. Of 24 label permutations just one preserves this transition graph. If each test contains a single exceptional unordered triple, six permutations survive. The latter variant loses the rigidity argument. The two displayed maps share seven outputs. The missing map fails each test on six ordered inputs.

This is a finite control. Higher stages are never enumerated. [Strong](../standalone/SevenConsistency.lean#L134) covers arbitrary families, including the empty family. The limit proof uses arbitrary nonempty directed families. [The ternary bound](../standalone/SevenLower.lean#L60) guarantees representation at all smaller sizes. The displayed map is the obstruction at seven. The [nontriviality theorem](../standalone/Seven.lean#L36) and [failure of 2-coherence](../standalone/SevenResult.lean#L29) give independent constraints on the carrier. [Action](../standalone/Core.lean#L9) records continuity separately. [Joint continuity](../standalone/Seven.lean#L50) follows by the directed diagonal argument on page 4. This added general lemma uses no axioms. [Coherence](../standalone/Quantitative.lean#L10) uses same-universe families, including the subtype of any subset of the carrier. The bare order is not assumed rigid. The theorem does not decide the existence of proper injective application endomorphisms.

## Publication

Build [C012.tex](../research/claims/C012.tex) with the [shared style](../research/claims/tlca22.sty) using the [documented dependencies](publication.md). The six-page paper separates the example from the full TLCA question. The final sentence of [C011](../research/claims/C011.pdf) now points to the example. Its mathematical proof is unchanged. [Previous edition and hashes](tidy.md).

```sh
python3 research/render_paper.py "$FONTDIR" C011 C012 --cached
```

| File | SHA-256 |
| --- | --- |
| C011.tex | `0ee079c1ed5d7111e231473bf57806ae0a7d6438fc5073c76ec9591271bf21a8` |
| C011.pdf | `43daa13e58fc70f26b5d0fb469c37bd782bcfd56651aa3337b23aa4e29e7fb16` |
| C012.tex | `7efd6fc96ad51f2894217bfc61b26fd31d2be080695c00f5eb783e508fd033f3` |
| C012.pdf | `105520869dc982af4a909c1588f941315e7a3f1452c69be967e4c80471a3e674` |

The build uses Tectonic 0.17.0 and DejaVu 2.37. Both papers passed the glyph, width and page checks. C011 has 24 unique link destinations and C012 has 36, including 20 and 31 pinned Lean references respectively. The new paper and the changed C011 page were inspected after rendering.

Use a full checkout for the [historical check](publication_check.py). The repository infrastructure check does not invoke either proof kernel. Its receipt and the public file checks are recorded separately in [issue 43](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/43).
