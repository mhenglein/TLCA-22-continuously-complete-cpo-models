# Verification of the all-rank label bound

13 December 2026 · [Paper](../research/claims/C020.pdf#page=5) · [Source](../research/claims/C020.tex) · [A027](../research/approaches/A027.md) · [Readings](../reviews/local-rank.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/109)

## Formal part

[Proof commit](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/9b4276645dc7cdc6a00dc719a766049c64de16e3) `9b4276645dc7cdc6a00dc719a766049c64de16e3`, standalone tree `57a0621eadc4d982dcef72ac559b643969e9808e`. The full clean replay used Lean 4.36.0 from release revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Python 3.12.5 and one Lean thread on arm64 macOS. From the repository root with the release on PATH run

```sh
unset LEAN_PATH
LEAN_NUM_THREADS=1 python3 standalone/check.py
python3 results/local_rank_control.py | cmp - results/local_rank_control.txt
python3 experiments/22-private/check.py | cmp - results/22-private/controls.txt
```

PASS. The clean source clone stayed unchanged. [815 exact axiom checks](local-rank.txt), Lean default kernel accepted the export, Nanoda checked 6,076 declarations. Export SHA-256 `b6dc155569162c9a83ad51ee1b76088c815888e41c211ebda6792bb0247ad36d`. Transcript SHA-256 `bba29fa5fffdc2ac153aa7451efa714d6816cbf4921c8e118b59b1d6b1cbca4f`.

[The nine new checks](local-rank.txt#L816-L824) give no axioms for Bound, Last or coatom. Shorten, raiseRow, complete, admissible, interior and repetition use propositional extensionality, classical choice and quotient soundness. The [repetition control](../standalone/LocalRank.lean#L117) tests both a maximal two-label input and a nonmaximal pair of repeated labels in a three-label universe.

[LocalRank.interior](../standalone/LocalRank.lean#L91) implements the conditional interior bound of Lemma 5.2. Set s=k+1 in the Lean declaration. For the application in the paper this s is one below the rank being tested. List all labels once, and all distinct interior rows once. Restrict the preceding-rank premise to the chosen label type. Arbitrary covers must be at least as long as the number of distinct rows they cover. The theorem counts positions even when duplicates are present. The transfer to sets and the projected assignment, the global incidence weights, the strict constant and the corollary remain ordinary mathematics. The full Lean representation implication is still [through 56](../standalone/EndpointBound.lean#L68).

## Inequalities and controls

The [exact calculation](local_rank_control.py) checks both ends of the integer threshold for ranks 6–12 and computes the rational minimum using integral cover sizes at the next label count. It also reproduces [a weaker recurrence](../research/approaches/A027.md) at rank six. At ten labels the two estimates give 55 and 57 against the stronger bound of 60 in §4. The [numbers](local_rank_control.txt) are checks of a deduction, with no solver search, assignment or model inference.

## Publication

[Revised article](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/6a4dd240b3f122cd7cd65f881686e0d3917a44c5) `6a4dd240b3f122cd7cd65f881686e0d3917a44c5`. Python 3.12.5, Tectonic 0.17.0 and Poppler. In a clean checkout with full history and cached TeX bundle run

```sh
python3 research/render_paper.py --cached C020
python3 results/publication_check.py
python3 scripts/check.py
python3 scripts/reproduce.py --output "$(mktemp -d /tmp/TLCA-22-local-rank.XXXXXXXX)/receipt"
```

The new eight-page paper adds §5 and expands the formal section. All earlier mathematical statements, proofs, citations and 19 link targets in the [six-page edition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/beece43a98ca78b96bf1b32af3bd2c4980b80dde/research/claims/C020.pdf) remain. The other fourteen PDF and TeX pairs are unchanged. A fresh clone and a separate unpacking of the [source archive](../research/claims/TLCA22-sources.zip) built identical C020 files. In the unpacked archive `python3 render_paper.py --cached` reproduced all fifteen PDFs and the ZIP byte for byte. [Build instructions](../research/claims/BUILD.md) include first-time builds.

No significant warnings or missing characters. All eight revised pages inspected as images. The check counted 92 pages, 467 external link occurrences, 217 retained targets from the original comparison edition and 333 Lean links. It checked all 18 packaged files, PDF and TeX paths and README paper links. The check validates repository targets. It does not query all third-party sites.

- C020.tex SHA-256 `b39283d1f6dec325f77f21ba3b43da6f9832e05d8592fee2e87f3046dec3ebbb`
- C020.pdf SHA-256 `8c7e1e0b779234010f44df306784172ffff1c5df939703457f52c06b97c0f033`
- ZIP SHA-256 `511ee6d3fdbe4d27281ccf87477271ee59026d53a7cf692bf89cf8596abe097d`

Infrastructure reproduction is separate from proof replay. The [issue receipt](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/109) records the released SHA, clean checks, hosted results and public comparison.
