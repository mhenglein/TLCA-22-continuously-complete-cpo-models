# Independent readings of the extensional model

13 December 2026 · [C008](../research/claims/C008.md) · [Verification](../results/eta.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/21)

These internal AI readings were read-only. The readers did not write the proofs. They do not count as human peer review.

## From the question to the paper

[Reader 25](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/25) started with Honsell's sheet and the C006 statement, without opening Lean or other reviews. The reader reconstructed directed unions and joint continuity on page 2, graph evaluation by finite generation and the inverse by closure on page 3. The two inverses give uniqueness on the represented functions. On page 4 the reader verified the three-valued obstruction, the lower bound from the least range value, the exchange of the two relations and application equivariance of the swap. Surjectivity and extensionality give the binder case and closure gives independence of the assignment.

The reader requested precision about the graph domain, the bound on the range, the rule for an atomic label and the scope relative to Honsell. Page 1 now spells out a single u above all outputs. Page 3 states the criterion in both directions and names the empty-demand rule used to recover a label. Page 4 includes the equation for the action of the swap on interpreted terms. The result separates the assumptions in C006 from the full condition. A model deliberately missing continuous maps cannot witness full representation.

On the last paragraph the reader checked the direct witnesses for P, the inclusion P(x) ⊆ x and the two different results at b. The paper now says “same three-point range” and spells out the two inclusions in the constant-row example. No substantive objection remained.

## From Lean to the scope

[Reader 24](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/24) checked the definitions and proofs at [6022d63](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/6022d630ed998de52d0b61efa2cc44a3b409a1ce) and the [three-root addition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/0c6d5c12847dc8023d4f69dfdfed39eb26890ef1) without relying on the new paper. The reader confirmed the saturated points, finite bases, two inverses and extensionality on arbitrary points. The review also checked β and de Bruijn η, the minimum range and nontrivial selectors, the involution, commutation with application, equivariance and fixed closed values. In the addition, keep is represented, three is missing, their ranges and all closed-input results coincide, and their results at b differ.

Two qualifications affected the exposition.

1. Action stores separate continuity. The product argument is [joint](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/0c6d5c12847dc8023d4f69dfdfed39eb26890ef1/standalone/EtaGraph.lean#L56) together with [monotonicity](../standalone/Core.lean#L18). Page 2 proves both and links the paired-limit calculation.
2. The class Complete uses families indexed in the universe of the carrier. This includes all subsets of the carrier. [Range reindexing](../standalone/Order.lean#L31) and [continuity on arbitrary families](../standalone/Order.lean#L49) explain why the convention has no size restriction on directed subsets. Page 2 makes this explicit.

During integration we corrected the comparison with the old non-extensional example. A rule returning the bare A on demand A distinguishes the two inputs before quotienting, but its outputs still have equal rows. The corrected nested rule on page 1 returns a rule with empty demand. That output already differs from bottom on the empty input. This correction concerns only the explanatory example in C007's semantics. Neither the Lean proof nor either graph identity depends on a quotient.

## Related work

[Reader 22](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/22) compared extensional webs, information systems, the full quantifier and logical relations. The reader raised the question of checking an information-system morphism on the full exponential. We deliberately make no such claim. The b-morphism in Definition 2.5 of [Bucciarelli, Carraro and Salibra](https://arxiv.org/pdf/1303.7329) yields full reflexivity via Proposition 2.3. C008 verifies the required interpretation directly and identifies a smaller function space. The [source comparison](../sources/eta.md) gives the distinction and the limits of the search. No priority conclusion follows.
