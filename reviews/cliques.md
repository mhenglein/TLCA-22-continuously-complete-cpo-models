# Independent readings of C007

13 December 2026 · [Statement and proof](../research/claims/C007.md) · [Verification](../results/cliques.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/17)

Three separate read-only AI agents contributed the following checks. They did not write the proof or edit the project. These are internal checks, with no claim of human peer review.

## Reconstruction from the paper

[Reader 20](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/20) read Honsell's question and the restricted assumptions, then reconstructed the proof without opening Lean. The reader obtained directed unions and meets, simultaneous continuity by collecting a finite demand, and preservation of the lifted relation by any row. Conversely the graph has coherent outputs on compatible inputs by monotonicity on their union. It recovers each output on a finite subpoint. The reader obtained the environment argument, the binary tests and the missing order automorphism. No fatal error was found.

The reader asked for explicit treatment of diagonal coherence, the two implications for rule pairs, changing environments and the identification of N with the canonical graph. Page 1 gives the recursion and induction arguments. Global reflexivity is true, though the proof of x ~ x only needs the diagonal in the definition of point, together with H implying R. Page 2 separates the R and H tests. Page 3 explains directed limits through a fixed finite demand under a binder, ξ across environments and both β steps for N.

The reader also cautioned against using {A,C} as a point or calling the permutation an automorphism of application. Page 3 states that {A,C} is only a mask. The swap is an order automorphism. Its action on rule trees is the identity. The paper specifies nonempty directed suprema. A rule with empty demand can fire at bottom.

The reader rechecked the revised paper and found one scope ambiguity in the final sentence. It now states that this model's closed theory equals neither λβ nor λβη. An extra equation alone does not prove that its theory contains every βη equation.

## Formal definitions and proof

[Reader 19](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/19) inspected the model against the source and C006 independently of the draft. At [f738eda](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/f738eda06d45151123a9b8ddf598073e8b5c3715) the reader confirmed the pointed dcpo, both directions of the representation criterion, β and ξ, order on normalized rows, meet, all binary tests, both exclusions and failure of extensionality. The reader flagged two details.

1. Action stores continuity in each argument. The simultaneous directed-family argument should be explicit. We added [joint](../standalone/Example.lean#L200). It takes one common stage above the stage of the rule and that of the entire finite input. Monotonicity in the product is [am](../standalone/Core.lean#L18).
2. The [range theorem](../standalone/Example.lean#L136) already proves exact size by ruling out any cover by two points. To exhibit the three values directly, [values](../standalone/Example.lean#L169) checks the empty input and both singletons by membership. [selectors](../standalone/Example.lean#L190) also witnesses distinct closed denotations at every assignment.

The formal reader accepted the three additions at [30318f9](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/30318f987ac4f10c5623c4f817dc61a7d9bd6ac6) and asked that both monotonicity and preservation of joint suprema be stated. Page 2 now gives both. The reader referred to the earlier count of 60 checks. That run predates these three additions. The [final replay](../results/cliques.txt) is the evidence for the expanded set of 63. No mathematical dissent remains.

## Related work and boundary

[Reader 18](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/18) compared earlier coherent webs, stable functions and logical relations. The [source notes](../sources/cliques.md) give the checked references and limitations. No priority inference follows from this search.

C007 shows that the assumptions in [collapseOfMeet](../standalone/Context.lean#L117) do not force full representation. It provides no example in the extensional subclass. It does not change the previous results for full models, filters or the different ω₁ convention. The restricted theorem was applied as written without changing its hypotheses.
