# Two readings of exceptional values

14 December 2026 · [C028](../research/claims/C028.md) · [Approach](../research/approaches/A036.md) · [Evidence](../results/one_extra.md)

Two independent internal AI readers worked from clean snapshots of the [initial paper](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/3f0ac9215691a0683854eba04387903cb9f85f55) and [expanded paper](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/c8a9dc60b773fe493e1839803a4da566382f7b64). One reconstructed the mathematics without Lean. The other compared the statements with the definitions, proof files, controls and recorded replay. The lead ran the build and fresh kernel replay separately. These are internal reviews.

## Mathematical reconstruction

[Reader 164](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/164) checked the propagation argument, the six traces from a projected sink, the exchange gains on 14 pairs, 12 and 4 triples and one four-set, and the setting of C017 and C018. In the new estimate observe which pair values disappear on deleting A. A larger deletion can only increase this observation, and retained indices cannot appear in it. At λ missing labels, the cap forces a nonempty observation on each deletion of size at least λ. Complementing yields the assignment of rank s−λ+1 when 2 ≤ λ ≤ s. The rank-one premise is trivial. The half bound at s = 1 and λ = 2 needs no rank-zero premise.

The reader reconstructed both cases for the empty observation. Either it occurs on another input, or every singleton must survive. The second case forces the identity, so excluding the empty input still suffices. For the examples the added Z has size λ−1 and any deletion pattern outside Z occurs. The uniform estimate for λ > 2 uses the lower-rank inequality as stated. The sharp examples refer to abstract lists only.

**Objection and resolution.** The reader initially withheld the rank-seven conclusion. Why must j witness nonfreeness of W ∪ {j} in Lemma 4.1? For each x ∈ W, the size k−1 input (W ∖ {x}) ∪ {i,j} has a proper value containing V ∖ {x}. It omits x. The same omission holds on the smaller input (W ∖ {x}) ∪ {j} by monotonicity. Hence no x in W is a witness. The [clarification](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/b832f9e6be4e59645844b27cfdf8dd10426377f1) spells out that inference. The reader checked this argument and the resulting two omissions and withdrew the objection. No mathematical objection remained to 111 subject to the cited earlier lemmas.

## Formal and scope reading

[Reader 165](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/165) found the observation, the complement, the nonempty-input argument and the [Lean conclusion](../standalone/OneExtra.lean#L155) consistent. Only an abstract observation of the actual values is used in this theorem. The reader checked the axiom report and ran the direct controls, without a second heavy build. The earlier Lean links pin the earlier declarations and the new link pins the [added theorem](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/94777c3e62e33d6088175c6bb1c8ee640adb871a/standalone/OneExtra.lean#L155). The PDF formula for λ changed from the size of the complement to m minus the size of the union, which the reader confirmed is equivalent.

The reader identified three limits worth making explicit.

1. The rational check used the stronger 7u+t for the seven-cover count. The reader recalculated with 8u and the inequalities still passed. The six-cover calculation already uses exactly the common 8u bound. The [revised control](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/f84167d25c8b1546c08043f486b2555368ae6dd4) now checks this explicitly at every label count.
2. The 34 profiles missed s = 1 at λ = 2. The same revision exercises that boundary at ranks six through nine.
3. The optional inner rows on seven indices in the arithmetic list are not required in the covering argument. The first table treats six and seven together. The second selection in C028 is used only from eight. Keeping additional numerical rows makes the conditional comparison stronger without claiming that they apply to every assignment.

The formal reader rechecked the clarified Lemma 4.1, the comparison of the two rows and the four boundary cases. All 1,358 comparisons, 34 profiles and boundary tests passed on rerun. No objection remained. Applicability and the entire count still rely on the paper proof. The [full division of work](../results/one_extra.md) records what Lean actually checks.
