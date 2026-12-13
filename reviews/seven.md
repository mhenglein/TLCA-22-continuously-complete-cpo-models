# Independent readings of the seven-output example

13 December 2026 · [C012](../research/claims/C012.pdf) · [Proof under review](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/a750c30cbe350fba7051405ad83129f5569c3802/standalone) · [Reproduction](../results/seven.md)

These are separate, internal AI reviews. The integrator records the evidence and any repairs. Neither reader wrote proofs or ran a build.

## First reading from Honsell and the paper

[Issue 49](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/49). Before opening Lean, project background or prior reviews, the reader reconstructed the finite stages, inverse limit, row criterion, two maps and the strategy for fixing all points. The reader flagged a blocking scope objection to the first five-page version. A missing map in one D says nothing about exact theories in other models. The reader also questioned whether the finite consistency, limits, binder, witnesses and rigidity had enough detail to check.

We agree with the logical objection to any universal inference. [C012](../research/claims/C012.pdf) is a separate sharpness theorem. It proves βη soundness, with no converse. The first page now says explicitly which model fails continuous completeness. The [main paper](../research/claims/TLCA22.pdf) supplies a different argument for both original quantifiers. No transfer from the example is used.

The expanded version addresses the following points.

1. Pages 1–2 specify the maps by a table, distinguish witnesses from labels and intersect two bounds in each coordinate. The related upper triples used in this argument may be different. Arbitrary families, including the empty one, are allowed.
2. Pages 2–3 distinguish pointwise joins, column joins, pair bounds and preservation by evaluation. Projecting a coordinate maximum gives the preceding maximum because it belongs to that image and bounds it. A family bounded at each level need not have obviously compatible coordinate joins. The proof takes a directed supremum of embeddings of those joins.
3. Page 4 defines finite approximants in the limit, proves both evaluation identities, explains stability and the two suprema, and gives both inequalities for the code formula. Raw evaluations need not be compatible.
4. Page 5 treats the parameter and bound argument separately. Projection of related evaluations and pair bounds give the binder property. Extensionality justifies ξ and η. Marking is preserved by coordinate stabilization. The two maps have exactly the same range. The cited [quantitative theorem](../standalone/Quantitative.lean#L53) predates and does not import this example.
5. Page 6 uses the specific two- and four-value bounds for cuts and exchanges. A ground overlap requires an upper bound, so an absent overlap never requires an unavailable union. The three moves are specified on every label and the projection induction gives both identities.

## Challenge to the successor step

The second reading accepted the narrower scope but proposed a counterexample to the [induction hypothesis](../standalone/SevenStage.lean#L13). Write ca, cb, cc for the three ground singleton constants. The triple (ca,cb,cc) is related and has no common upper map. Now consider three triples (ca,0,0), (cb,0,0), (cc,0,0). The reader suggested the related triple itself as an upper triple for those three members.

It fails the premise. A single first coordinate would have to dominate all three constants. Evaluating that coordinate at zero would give a ground point containing three labels. The proposed triple puts the labels in three different coordinates. Page 2 now quantifies the bound for each fixed coordinate explicitly. This is also why the pointwise join on page 3 is justified. The order of the first move on page 6 is to discard a and then send b to a. The codomain is acd on the source bcd. The text now specifies the order of the two operations and why the finite exchange is continuous.

A separate finite check at the value of the proposed maps on 0 passes. Run from the repository root.

```sh
python3 -B - <<'PY'
from results.seven_control import POINTS, allowed
abc = tuple(map(frozenset, "abc"))
assert all(allowed(abc, j) for j in range(3))
assert not any(all(x <= u for x in abc) for u in POINTS)
PY
```

On reconsideration the reader withdrew the mathematical objection. Three entries from one column use the same coordinate of the upper triple. Three entries drawn from two columns use a common bound of those two coordinates. The reader requested an explicit statement and clearer move captions. Pages 2–3 now give the exact coordinate condition. We retained “drop a, b → a” on page 6 and stated the order of operations, since the map is defined even on points containing a.

## Definitions and proof

[Issue 48](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/48). A separate reader inspected the committed definitions, dependencies and final declarations at [d866f04](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/d866f0462a80e362342e3145b443a3004e703b3e), then reviewed the [joint-continuity addition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/a750c30cbe350fba7051405ad83129f5569c3802). No substantive mathematical gap was found under [C011](../research/claims/C011.pdf).

- [Stage and instantiation](../standalone/Seven.lean#L8) discharge the data. [Sharp](../standalone/SevenResult.lean#L48) is a conjunction on one carrier, application and interpretation. It requires no example hypothesis at the final use.
- [Limit](../standalone/SevenLimit.lean#L68) gives bounded joins, compact approximants and 3-coherence. The formal [coherence definition](../standalone/Quantitative.lean#L12) uses same-universe families. This includes each subset indexed by its elements.
- [Application](../standalone/SevenApply.lean#L30) implements separate continuity, then proves order reflection. [Monotonicity](../standalone/Core.lean#L18) and the new [directed-pair lemma](../standalone/Seven.lean#L50) express joint continuity. The reader verified the diagonal argument and noted that this does not package a product function as a Lean `Cont` object. The project defines [Cont](../standalone/Order.lean#L26) for self-maps only. The two-variable statement quantifies directly over directed families of pairs with their two coordinate limits. For a common upper bound of all diagonal evaluations, any mixed evaluation is below one of them by directedness. Apply continuity in one argument and then the other. Monotonicity gives the reverse bound.
- [Codes](../standalone/SevenCode.lean#L51) and [interpretation](../standalone/SevenBind.lean#L227) cover arbitrary parameters. The [closed-input statement](../standalone/SevenResult.lean#L24) quantifies over all assignments. It compares maps on denotations. The missing map has no code.
- [AtMost](../standalone/FiniteRange.lean#L10) admits repeats and extra list entries. A seven-entry list gives only an upper bound. The [lower bound](../standalone/SevenLift.lean#L46) uses nonrepresentation and representation through six. [The comparison](../standalone/SevenResult.lean#L38) transfers exact size by equality of ranges.
- The controls are nontriviality, failure of 2-coherence, unboundedness and failure of representation at seven. [Surjective rigidity](../standalone/SevenResult.lean#L15) uses application alone. No statement excludes proper injective endomorphisms.

The proof commit predates the [replay transcript](../results/seven.txt). The integrator checked the standalone tree against the proof revision and recorded the fresh two-kernel run separately. [The finite computation](../results/seven_control.txt) tests the initial data only.
