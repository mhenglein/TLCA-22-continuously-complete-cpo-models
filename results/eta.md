# Independent replay of the extensional model

13 December 2026 · [C008](../research/claims/C008.md) · [Proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/0c6d5c12847dc8023d4f69dfdfed39eb26890ef1/standalone) · [Transcript](eta.txt) · [Review](../reviews/eta.md)

## One command

Use Python 3.11 or later and the pinned Lean 4.36.0. Run from the repository root.

```sh
python3 standalone/check.py
```

Only the standalone directory is needed. The checker compiles in a fresh temporary directory, checks source and import lists, treats warnings as errors, compares the exact axioms for each root, exports their joint dependency closure and rechecks that export in Lean and Nanoda. Neither Lake packages nor the older formal directory enter this build.

## Scope and evidence

- [EtaWeb](../standalone/EtaWeb.lean) imports the earlier token syntax. It defines its own indexed relations, validity, entailment, closure, points and finite generation. [EtaGraph](../standalone/EtaGraph.lean) proves joint continuity and both inverse laws. The [criterion](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/0c6d5c12847dc8023d4f69dfdfed39eb26890ef1/standalone/EtaGraph.lean#L160) quantifies over all self-maps. [Extensionality](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/0c6d5c12847dc8023d4f69dfdfed39eb26890ef1/standalone/EtaGraph.lean#L154) quantifies over all points.
- [EtaModel](../standalone/EtaModel.lean) constructs the interpretation, proves βη soundness for all assignments using renaming and substitution, then combines soundness and the C006 exclusion into strictness. The [counter](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/0c6d5c12847dc8023d4f69dfdfed39eb26890ef1/standalone/EtaModel.lean#L94) uses the meet of the selectors and existence of directed joins. It has no dependency on the full-model proof. [EtaExample](../standalone/EtaExample.lean) checks the actual three outputs, the bound of two, distinct closed selectors and the exact separation.
- [EtaSwap](../standalone/EtaSwap.lean) proves a missing involution preserving order and application, its action on all terms under transformed assignments, and the resulting fixed points on closed terms. The [comparison](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/0c6d5c12847dc8023d4f69dfdfed39eb26890ef1/standalone/EtaSwap.lean#L246) uses the very same carrier and interpretation. It checks equal ranges in both directions, equality for every closed term and every assignment, disagreement on b and opposite answers to representability.

## Receipt

PASS from a fresh `git clone --no-local` of `0c6d5c12847dc8023d4f69dfdfed39eb26890ef1`, clean before and after. The standalone Git tree was `dcfec51bb255a4aca47c9cb23f284ce43b34ece1`. Python 3.12.5 and Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` on macOS arm64 ran with two Lean threads.

- All 105 exact axiom checks passed. Of 42 new roots in Independent.Eta, peel uses no axioms. The six roots binary, collapse, both, strict, minimum and separation use propext, Classical.choice and Quot.sound. The remaining 35 roots, including both inverse laws, sound, automorphism and sameObservations, use only propext and Quot.sound.
- Negative controls rejected a missing separation report, Classical.choice added to the criterion and Quot.sound removed from the automorphism. All three mutations used copies of the fresh audit text in memory.
- The default Lean kernel accepted the fresh export. Nanoda checked 2,854 declarations with no errors. This export's SHA-256 was `ff040b10e6a1be6a721b81cbe06707d2aa705f2ee52eb50857264a92781c37a9`. Acceptance by both kernels is required. Export order can vary.
- [6022d63](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/6022d630ed998de52d0b61efa2cc44a3b409a1ce) passed 102 axiom checks and both kernels before the three comparison roots were added. The transcript here belongs to the later 105-root proof. The initial one-relation milestone was checked by elaboration separately.

The infrastructure gate is independent. Use `python3 scripts/reproduce.py --output /path/to/a/new/TLCA-22-receipt` on a clean committed tree. Its experiment manifest is empty. Its optional formal step refers to a separate earlier proof. [Issue 21](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/21) and [issue 23](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/23) record the remote revision and checks.

## Paper

Run `python3 research/render_paper.py /path/to/dejavu C008` with ReportLab 4.4.9, DejaVu Sans and Serif in regular and bold, and DejaVuSansMono.ttf. The [four-page PDF](../research/claims/C008.pdf) was inspected with pdftoppm. The 27 Lean links were checked against declaration lines at the proof revision. The local claim links and external sources resolved. Rendering the two older papers produced byte-identical copies. PDF SHA-256 is `ef076e4202c6dd1c47e57234782751577fb55dadfa83c1c81f9859111f7ff441`.
