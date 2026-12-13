# Direct proof of representation through 56

13 December 2026 · [Statement and assumptions](../research/claims/C017.md) · [Proof](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/1f0ab49841791358a52c3635a82ebe1fddc80434/standalone) · [Readings](../reviews/endpoints.md) · [Integration record](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/83)

## Clean replay

The [previous proof](layers.md) ended at 53. A fresh clone of `1f0ab49841791358a52c3635a82ebe1fddc80434` with standalone tree `58088e31de7f7eb4678e1f3c6cdf4c642ee5cb7c` was clean before and after the run. Python 3.12.5 and Lean 4.36.0 (arm64 macOS, `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) compiled 114 modules and the audit. Use Python 3.11 or later with that Lean release on PATH.

```sh
unset LEAN_PATH
LEAN_NUM_THREADS=2 python3 standalone/check.py
```

PASS. [Transcript](endpoints.txt). All 646 exact axiom checks passed. The [46 additions](endpoints.txt#L602-L647) comprise four without axioms, one with propositional extensionality alone, one with that and quotient soundness, and forty with both and classical choice. The default kernel accepted the export. Nanoda checked 5,158 declarations with no errors. The export had SHA-256 `0630d3e995a8d5d421704d4301e1bbfb0e909d4a303f93d49840a0d79a09c3ab`. Transcript SHA-256 `c30feafeb4d06a5dd59df8321c9e6b8906311ae9f4155f0869c0582df63dfdff`.

The [main implication](../standalone/EndpointBound.lean#L68) assumes no bound on coherence or cardinality. The table proof counts distinct entries and the final implication handles all finite covers, including repetitions. The direct choice of five labels replaces a projection argument. The fractional calculation of §5.2 and the stronger formulas depending on the size of the block in Lemma 5.2 remain paper proofs. The formal alternative gives the stated jump and the 8–15 label interval.

## Controls and limits

```sh
python3 -B results/layer_control.py | cmp - results/layer_control.txt
python3 -B results/endpoint_control.py | cmp - results/endpoint_control.txt
python3 -B results/charge_control.py | cmp - results/charge_control.txt
```

The [new check](charge_control.py) minimizes the integer constraints separately for each number of marked labels. The [output](charge_control.txt) allows 57 entries for 8, 9, 10 and 11 labels. This does not construct such tables. Larger Z, P or N cannot reduce the lower bound at fixed m and s. At eight labels a concrete table gives nine units for a value with allowance eight, refuting an unrestricted version of the per-value inequality. The nine-label test orders entries by inclusion in both components of a pair. It gives 326 entries but just 296 supports. Two incomparable entries have equal support. Each marked label still gives 25 distinct local values on the short inputs. The older [separate controls](endpoint_control.txt) test the counts when zero, one or two endpoints are missing. Script SHA-256 `942f8c5938bbaeb70989ba01db213c1761a400b2faddbb050ec168de6c9e60e2`. Output SHA-256 `72947fcfb4bd5c84cf6227973e1690998f9145516a623e476c16dc5fca7b81c8`.

## Article and archive

From a full clone with Python 3.11+, Tectonic 0.17.0 and Poppler, run

```sh
python3 research/render_paper.py
python3 results/publication_check.py
```

At [6f75c69](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/6f75c69f003b593902521609978f95e1a0472b61) a clean clone reproduced [C017](../research/claims/C017.pdf). A separate extraction of the [source archive](../research/claims/TLCA22-sources.zip) rebuilt all twelve articles and the archive byte for byte, using the cached bundle and one engine at a time. The other eleven pairs of source and PDF files and the build inputs were unchanged from [the previous edition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/9db9c37a9c06041abf2b911240d86a77b5d52af3). Inspection of all eight rendered pages checked the line breaks, proof order, tables, reference list and page transitions. No missing glyphs, overflows, unresolved cross-references, undefined citations or significant warnings were found.

The [publication check](publication_check.py) with the revised README counted 69 pages, 382 destinations counted per article, 217 links preserved from its baseline, 275 pinned Lean lines and 15 standalone source files. A separate comparison against 9db9c37 checked all 21 previous C017 destinations, including the earlier Lean revision. All remain in the new set of 34.

| File | SHA-256 |
| --- | --- |
| C017.tex | `958363642f4eed7f813afd3fdb42520ade88c1f4b202dc92f8df2e93e32557b3` |
| C017.pdf | `a14a7346fd7ceeb84a45948d0753b82fa3eb3d18dff8e9a56323b7e68577ea69` |
| TLCA22-sources.zip | `3f6fa21ffab98c87b598c05e4591e39181f5bf3d0e9794baeeffbcb14e392ce5` |

See [issue 83](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/83) for the integrated revision, CI and public file checks. The template reproduction command tests infrastructure only. Proof replay and the finite controls have their own commands above.
