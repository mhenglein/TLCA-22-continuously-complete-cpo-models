# Independent proof reviews

This record covers the earlier standalone proof. See the [current check](../results/context.md) and [new reviews](../reviews/context.md).

13 December 2026. Separate AI readers who did not write the proof. No human peer review is claimed. [Formal transcript](../results/standalone.txt) and [paper](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/research/claims/TLCA22.pdf).

## Source and Lean definitions

[Issue 10](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/10). Read-only review of [7c32a24](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/7c32a24db2ba9b7f4410126288936a2583bad5e9/standalone). The audited Lean files are unchanged at 85d51c3.

The reviewer checked Honsell's question against the model laws, representability, the variable and binding operations, the generated β and βη congruences, the head argument and both theory exclusions. They found no missing hypothesis, hidden extensionality or dependence on Peng's proof. The check distinguished classical selection of a representative from the theorem giving monotonicity of normalized codes. It did not run the build.

Two scope questions needed explicit answers.

1. [Action](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Machine.lean#L9) assumes continuity in each argument. Joint continuity gives both clauses by fixing one coordinate. Thus the exclusions apply to the stated models. Conversely, in a directed family every mixed pair is dominated by a pair of the family, so separate continuity suffices for joint Scott continuity. Page 2 now gives this argument. There is no separate Lean equivalence theorem for a product-domain interface.
2. [Complete and Cont](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Order.lean#L22) test families indexed in the carrier's universe. The subtype for any directed subset has that universe. Any larger indexing type can be replaced by the range. The paper now says this explicitly.

## Paper reconstruction

[Issue 11](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/11).
The first reader reconstructed the order, counter and syntax arguments from Honsell's sheet and the two paper sections, without opening Lean or Peng. They found no fatal gap under the stated interpretation laws. They identified head reflection as the hardest part to check on paper.

Their suggestions led to the following revisions.

* Name the stage sets V(n) and codes w(n). Give the backward induction including the case where a stage already stops the loop early. Derive T = a explicitly before applying either suffix.
* Exhibit K as its own link witness. Explain that each failed pair would yield a smaller one, so choosing successors past both stabilization indices is impossible.
* State why the argument needs ξ in addition to surjectivity. Give both parallel contraction rules and the exact cost of substituting a duplicated or discarded argument.

The integrated proof files are unchanged. I checked the new text against [Clock.limit](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Clock.lean#L51), [Kit.joins](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Joins.lean#L64), the [parallel reduction](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Parallel.lean#L8) and [head step simulation](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Head.lean#L111).
