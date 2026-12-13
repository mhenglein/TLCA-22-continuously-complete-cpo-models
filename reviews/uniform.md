# Uniform threshold audit

13 December 2026 · [Statement](../research/claims/C013.md) · [Proof under review](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/a3e3e12219d6a55e19c80a4d892bb3622eb1ac84/standalone) · [Checks](../results/uniform.md)

The mathematical and formal readers are independent internal AI reviewers. The integrator owns this written record.

## First reading · [issue 56](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/56)

The mathematical reader worked from the statement and paper before consulting any formal source. The proposed route counts outputs from a failed tuple test, builds a finite order with increasingly permissive faces, iterates restricted function spaces, and uses the first coordinate for the two maps and the automorphism test. The reader found no counterexample, including at arity two, but judged the draft a proof sketch. In particular the reader requested more detail on the following points.

- Why the witnesses can be assigned to the columns. Page 2 now spells out the bijection from n distinct labels to n singleton columns, even if the witnesses repeat.
- Why joins and coherence pass to the next stage and to the limit. Page 3 separates the two conditions on the function tuples, covers repetitions and empty joins, and proves the least-bound property using the adjunction. Projections need not preserve all joins.
- Why the code varies continuously with parameters and satisfies both tests. Page 4 now gives the upper-bound argument at every input and tests the projected code on the embedded arguments.
- Why the arity is exact and the projection induction fixes every point. Page 1 now uses the unbounded embedded tuple directly. Page 5 gives both induction equations and specifies where surjectivity enters.

The reader distinguished this auxiliary incompleteness result from the original exact-theory problem. The revised opening makes the distinction explicit.

## Source reading · [issue 55](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/55)

The formal reader inspected the committed proof without building it. The reader traced [separation](../standalone/Uniform.lean#L46) to [Sharp](../standalone/UniformResult.lean#L52) and checked the instantiated ground order, [limit](../standalone/UniformLimit.lean#L101), [two directions of the representation criterion](../standalone/UniformCode.lean#L52), closed comparison and [surjective rigidity](../standalone/UniformResult.lean#L17). No hidden model argument or extra hypothesis on the endomorphism was found.

- [Continuity](../standalone/Order.lean#L17) uses nonempty directed families. Maps need not preserve bottom.
- The reader correctly observed that [Action](../standalone/Core.lean#L9) uses separate continuity, but initially reported the implication to joint continuity as unformalized. [Seven.joint](../standalone/Seven.lean#L50) already proves it for every such action, with arbitrary directed indices. Its proof uses a common later index for each pair.
- Finite sizes count distinct outputs via list covers and minimality. A list of length at most m covers at most m distinct points. Conversely any set of at most m points can be listed that way. There is no additional comparison theorem against a library cardinal in the proof.
- At the reviewed revision the registry still recorded an active attempt. The finite checks concern the starting order only. The separate clean replay and the publication record follow in this integration.

## Integration checks

- The initial stage is inhabited at every n ≥ 2. The old proof attempt for a strict subpoint of a singleton used the desired conclusion recursively. The checked proof of [downward closure](../standalone/UniformBase.lean#L19) obtains the reverse inequality if the allegedly smaller point contains the singleton label. Antisymmetry then contradicts strictness.
- [Replacement](../standalone/UniformSupport.lean#L52) covers families indexed by arbitrary types at the same universe, including the empty family. Selections may repeat a member. A common bound after deleting a coordinate of a function tuple belongs to the preserving function space.
- The movement order has two independently checkable directions. [Coverage](../standalone/UniformLabels.lean#L13) of a target face forces the inequality on missing labels by just one test. [Partial transposition](../standalone/UniformMoves.lean#L202) realizes each allowed strict inequality. Identity realizes equality.
- A point of the initial order need not itself be a closed denotation. The separate unary relation proves agreement on closed inputs. One map explicitly lacks a code. This is an example for the finite representation question. The [original exact-theory proof](../research/claims/TLCA22.pdf) is separate.
- No proper injective endomorphism is excluded by surjective rigidity. The family gives realizable minima. Other minima are a separate classification question.
