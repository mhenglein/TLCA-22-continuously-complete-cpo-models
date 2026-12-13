# Independent reviews of the context theorem

13 December 2026. The two readers did not write the proof. These are AI reviews. No human peer review is claimed. [Lean source](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/1038fd6b8954b49bea2ee06ab0ed46c66622b3ec/standalone) · [Paper](../research/claims/TLCA22.pdf) · [Clean replay](../results/context.md)

## Scope

The formal and paper readers have separate assignments. [#15](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/15) checks the statements against Honsell. [#16](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/16) reconstructs the proof from the new paper independently of Lean.

## Formal reading

The [formal reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/15) checked the clean proof at 1038fd6 against [Honsell’s original](https://tlca.di.unito.it/opltlca/problem22.pdf). The reader reported no formal counterexample. They inspected the following points independently of compilation.

- [Exact](../standalone/Context.lean#L95) quantifies over all closed pairs and all environments. [The application equation](../standalone/Result.lean#L14) supplies both exclusions. Extensionality is optional. Pointedness follows for the original class, using directed completeness.
- [Cancellation](../standalone/Head.lean#L229) uses the divergent prefix in one direction and application congruence in the other. Scoped terms and arbitrary environments enter the semantic half. No assumption of normalization of the argument is present.
- [Sequence infima](../standalone/Tests.lean#L110) and [compact descent](../standalone/Joins.lean#L14) eliminate the arbitrary well-order. Local witness choices still use classical choice.
- [The alternative](../standalone/Context.lean#L117) explicitly assumes the selector meet, binary representation, the order implication for N and one of the two limit conditions. The result gives no general theorem on arbitrary filter models or on ω₁ continuity.

The reader flagged the use of K (S K K) as an auxiliary selector. Page 6 now confines this replacement to the common-bound proof. The clock uses the actual syntactic L. No inequality or equality of codes for the two ways of writing the second selector is needed. In particular the singleton model is allowed. The reader made no edits and ran no builds.

## Fresh paper reconstruction

The [other reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/16) started with Honsell and read the four Markdown sections in order, without opening Lean. The [first paper revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/cd4ac39dceee4d2bf36a290ab52c1b2ac5cdd0f5/research/claims/TLCA22.pdf) was reviewed separately from the later clarifications. They reconstructed the greatest-small-point argument, the common equation and head-divergence cancellation. They reported no counterexample to the result and raised four points about the written proof.

1. They read the compressed binder in the pairing term as an undefined expression. It meant three bound variables. Page 5 now gives P = λt y z. z t y and both projections, then computes the two rows. The [formal pairing](../standalone/Model.lean#L36) already has this meaning.
2. Page 6 now shows both comparisons in z z ≤ (z z) z ≤ (K z) z. Page 3 also groups the guard inequality explicitly.
3. Page 4 now states the [weighted substitution lemma](../standalone/Parallel.lean#L40) with occurrence counts, the two η overlaps, the lexicographic decrease and the contrapositive that protects the final argument. The paper compresses routine structural inductions. The linked Lean proofs supply those inductions.
4. Page 7 specifies the descending sequence, the identity from its stabilization index onwards, descent from a compact member of the upper bounds and stabilization of both coordinates of the alleged failed pairs.

The reader's concern about the pair term was a barrier to reconstructing that step from the notation. The integrator checked the revised calculation against [code monotonicity](../standalone/Model.lean#L43), [the stage calculation](../standalone/Clock.lean#L93), [head simulation](../standalone/Head.lean#L111), [stopping](../standalone/Tests.lean#L150) and [joins](../standalone/Joins.lean#L112). The final wording distinguishes a representative in each image class from arbitrary η-expansions. There is no remaining reported mathematical objection. The last editorial changes were checked by the integrator. Neither reader ran the builds.

## Boundary

The two alternatives are sufficient conditions. The reviews did not establish a nontrivial model that satisfies the restricted hypotheses while lacking full representation. They do not assert priority for the context argument. For the exact model laws in [the problem](../research/problem.md) both original cases are covered.
