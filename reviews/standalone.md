# Independent proof reviews

13 December 2026. Two separate AI readers. Neither was a proof writer. These are reviews, not human peer review. [Formal transcript](../results/standalone.txt) and [paper](../research/claims/TLCA22.pdf).

## Source and Lean definitions

[Issue 10](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/10). Read-only review of [7c32a24](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/7c32a24db2ba9b7f4410126288936a2583bad5e9/standalone). The audited Lean files are unchanged at 85d51c3.

The reviewer checked Honsell's question against the model laws, representability, the variable and binding operations, the generated β and βη congruences, the head argument and both theory exclusions. They found no missing hypothesis, hidden extensionality or dependence on Peng's proof. The check distinguished classical selection of a representative from the theorem giving monotonicity of normalized codes. It did not run the build.

Two scope questions needed explicit answers.

1. [Action](../standalone/Machine.lean#L9) assumes continuity in each argument. Joint continuity gives both clauses by fixing one coordinate. Thus the exclusions apply to the stated models. Conversely, in a directed family every mixed pair is dominated by a pair of the family, so separate continuity suffices for joint Scott continuity. Page 2 now gives this argument. There is no separate Lean equivalence theorem for a product-domain interface.
2. [Complete and Cont](../standalone/Order.lean#L22) test families indexed in the carrier's universe. The subtype for any directed subset has that universe. Any larger indexing type can be replaced by the range. The paper now says this explicitly.

## Paper reconstruction

[Issue 11](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/11). Review in progress.
