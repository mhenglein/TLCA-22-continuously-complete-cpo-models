# Internal review of the second count

14 December 2026 · [Assignment](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/123) · [Reading copy](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/ff48d96d2ba2564f767b6a9672cce152b30d2074/research/claims/C023.pdf) · [Article](../research/claims/C023.pdf) · [Proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/6a13818d1dd4b82e6df53b781968f18c15ca3b07) · [Evidence](../results/omissions.md)

Independent AI readers worked read-only. The lead owned the manuscript, source and checks. These are internal readings. The original TLCA answer has a separate [review history](context.md).

## The nine-label obstruction

[Issue 126](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/126). The reader reconstructed the selection by returning to equation (3) of C021. In units of 1/420 the baseline is 1930. The two-extra, one-extra and small-cover rows give 2050, 2060 and 2049. All eight costs and the allowance of 39 agreed. The only location where an improvement of 35 might already have paid for another estimate is the small-cover row. Deduct its full 14, leaving 21 per endpoint, enough at two endpoints. The reader also reconstructed the disjoint-block contradiction by taking three triples on a single side.

Two qualifications mattered. The projected table must allow formal coatom entries for the reduction without counting them as observed outputs. The proof must also explain why all four members of a block are endpoints. The [clarification](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/4b52c2d3b3dd18b6a7149432e1bb23a4d1132ce1) makes both points explicit. The reader suggested invoking the two-smaller-values property of the selection. The article uses the weaker fact that every selected position at i has a witnessing input containing i and another label. A single unselected four-set position costs 105, exceeding 39. For a selected one, inclusion of its incident four-set is equality. No additional selection hypothesis is needed. The final block argument counts both sides directly, with at most two eligible triples on each side.

## The outer count

[Issue 127](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/127). The reader confirmed the tournament counts of 18 and 35, the list of 15, 20 and 15, and the nine fixed pairs and triples. With a seven-cover and eight incident colours the eighth equal-sized block would contain two private labels or coincide with a retained block. The first option would reduce the cover size.

The reader initially objected to the outline on two points.

1. At a six-cover the retained pair values may miss different labels in the common complement. The argument uses the sizes of the **two-colour** rows. Unless one of those is smaller, all such rows contain the complement. A new choice meeting five private labels exceeds the trace of every listed nonincident row. Without an additional output every such nonincident choice must be listed.
2. A cover just of the free five-set need not give a proper projection. The fresh minimum cover at a missed label a covers **all** projected labels. The resulting rank-five count uses values containing a. The free-set traces omit a.

The same reader rechecked §§4.2–4.3 at [ff48d96](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/ff48d96d2ba2564f767b6a9672cce152b30d2074) and withdrew both objections. The [revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/4b52c2d3b3dd18b6a7149432e1bb23a4d1132ce1) spells out the two different covers and why other partner choices must land in the list. Neither the private representatives nor the representatives of the second cover are required to coincide with the earlier choices.

## Fresh reconstruction

[Issue 128](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/128). The fresh reader reconstructed the normalization at 107, the cover projection, local alternatives, the nine-label obstruction and the strict comparison before relying on formal results. The reader found no material mathematical flaw. The reported dependency check covered C017, C018 and C020–C022. In the corollary, if A is a smallest nonface, the assignment U ↦ U ∪ (V ∖ A) is proper since no permitted U contains A. The reader independently ran the 1,183 comparisons and noted their conditional scope.

The [editing pass](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/3973d0974df62b5edeee51b77a244ae643bf8f80) names the table for rows three, four and six, expands the cost of 2049 and explains that each pair is covered by its own value. All theorem statements and formal premises remain unchanged. The reader used “unresolved original problem” in summarizing the remaining work. The open problem here is the subsequent finite-range classification. [C001](../research/claims/C001.md) records the resolution of the historical TLCA question. No change to that answer follows from this paper.

## Definitions and proof audit

[Issue 129](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/129). The independent source reader checked C017, C018, the projection and arithmetic sources and the audit declarations. The integer formulas match the intended terms, including the single division at nine labels, all minima, the truncated subtraction at large cover sizes and the range of tested labels. The unshifted 2161 in the nine-label argument uses a stronger estimate than the corresponding row in the weighted projection. They need not be identical.

The reader stressed that the formal inputs are abstract lists, covers and private-label hypotheses. The step from the injection to the finite cardinal comparison and the choice of a minimum cover are on paper, as are the selections and the complete model corollary. The [final clarification](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/ce0afa7ee7411bb0a873a65bc93651943af5c2b4) states the directed-set convention, the absence of a countability or fixed coherence requirement and the exact interface to Lean.

The reader initially objected that the rank-seven cap on the original output would not prove the six-cover projection is the identity. The cap in this step is applied to the projected assignment Q, which has rank six on six labels by Lemma 2.1. Thus |Q(J)| ≤ 6−6+|J| and extensivity gives equality of sets. The reader confirmed this after the clarification and withdrew the objection. No dissent remains about that step.

## Limits of the other approaches

[Issue 124](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/124) supplied the reduction to the labels outside the empty output and the failure of contractibility as a discriminator. The lead corrected “without changing” to “cannot increase” for the restricted number of values and added a strict example. [Issue 125](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/125) supplied the three-label entropy and face controls and tiny enumerations. The lead independently generated all upward coordinate families through four labels and recomputed the minima. [A030](../research/approaches/A030.md) gives the arguments and describes the two corrected transition tests for the path bounds.

[Issue 130](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/130) is exploratory. Its [correction](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/130#issuecomment-7684848745) distinguishes extension to an attainable output from inclusion in a larger output. The argument on blocks uses pair winners only on sets meeting all blocks. It is independent of the proof in C023 and no general matching theorem is assumed.

The fresh reader also checked the [block and matching note](../research/approaches/A030.md#upper-families-and-matching). The reader agreed with both matching equivalences and the block argument under the uniform choice of a winner for all other-block representatives. The reader flagged the phrase “original problem” for possible confusion. The revised note labels the tests separately. Taking the entire image in the output-cut inequality gives the unconditioned count. This particular substitution does not prove the stronger input inequality. On the midpoint example one can use two triples with distinct midpoints and all six larger sets to check the stronger test directly.
