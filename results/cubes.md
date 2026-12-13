# Quantitative theorem and finite witness

13 December 2026 · [C011](../research/claims/C011.md) · [Proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/2049ab056a9b87a7cc271fe22b39f08f2d026f3b/standalone) · [Full transcript](cubes.txt) · [Review](../reviews/cubes.md)

## Reproduce

Use Python 3.11 or later and the Lean 4.36.0 distribution on PATH. No external Lean packages are needed.

```sh
python3 standalone/check.py
python3 results/cubes_control.py
```

The first command builds all modules from copied sources in a temporary directory, rejects proof escapes, checks exact axiom sets, exports once and replays the export in Lean and Nanoda. The second is independent finite diagnostics only. Compare it with [the recorded output](cubes_control.txt). All 15 cases with 2 ≤ r ≤ m ≤ 6 pass on truncated powersets. Omitting the outside test incorrectly allows the top for every r < m in this family. This tests projections and embeddings. No infinite-model conclusion follows from it.

## Formal scope

- [Scott](../standalone/StepCodes.lean#L14) bundles bottom, bounded completeness and directed approximation by all compacts below a point. [Complete](../standalone/Order.lean) separately requires directed suprema. [Coherent](../standalone/Quantitative.lean#L12) quantifies over arbitrary indexed families in the carrier universe. Subsets are included by taking their subtype, and repeated indices do not help an unbounded list. Arbitrary larger index types can be replaced by the image.
- [Domination](../standalone/StepCodes.lean#L126) gives an equivalence. It uses only binary representation in addition to the structural assumptions. The [upper-bound argument](../standalone/StepCodes.lean#L87) takes the meet of two codes, never assumes a continuous choice of codes, and tests the diagonal on each compact trigger.
- [Finite obstruction](../standalone/CubeObstruction.lean#L33) and [minimization](../standalone/CubeObstruction.lean#L93) allow the retained trigger list to be strictly shorter than the code list. The [proper subsets](../standalone/CubeCount.lean#L8) are predicates supported on the retained list missing at least one index. [Enumeration](../standalone/CubeCount.lean#L337) proves completeness, absence of duplicates and length by recursion. Both projections and both embeddings preserve the relevant directed suprema. [Exact size](../standalone/WitnessCube.lean#L28) proves an upper bound and a lower bound against every covering list.
- The [witness](../standalone/WitnessCube.lean#L86) is existential. It need not be the original missing map. [Quantitative completeness](../standalone/Quantitative.lean#L43) needs no separate directed completeness since n-coherence already gives a finite obstruction. The [model specialization](../standalone/Quantitative.lean#L53) retains it. [Sharpness at two](../standalone/CubeControls.lean#L66) uses the C009 carrier. No sharpness at higher n is asserted.

## Receipts

A clean local clone at `2049ab056a9b87a7cc271fe22b39f08f2d026f3b` stayed clean. Standalone tree `297c62d1c1b548e3925183fd8a7a83867d23624b`. PASS for 186 exact axiom checks and both kernels. Nanoda checked 3,409 declarations. Of 36 additional roots, 3 require no axioms, 2 require only Classical.choice, 6 use propext and Quot.sound, and 25 use those two and Classical.choice. Export SHA-256 `4ee4f4663f3bdf9c7b686dbc5dbba8739a941ca2aedafc84673a1acaf731dc2c`.

Build the [editable paper](../research/claims/C011.tex) with the [shared procedure](publication.md), appending C011. See [issue 35](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/35) for final file readback and repository checks. These are separate from the Lean replay.

The four-page PDF was inspected after rendering. All 23 distinct embedded destinations matched the paper, including 20 declarations at the proof revision. TeX SHA-256 `f9f01ae396222cc530ca956b06394be541459b2df7bcb40611d47d7014098f42`. PDF SHA-256 `8ac60d7db873fca685a51d554791ecf7079ec4a07f7e065d1dde0db5885fe4be`. The clean-source comparison and public file checks are recorded in [issue 35](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/35).
