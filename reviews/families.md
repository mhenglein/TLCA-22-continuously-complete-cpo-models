# Independent readings of the finite characterization

13 December 2026 · [Article](../research/claims/C018.pdf) · [Lean revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/c67f9f2a2920c61bea7568fa31316e12418cd50e) · [Replay](../results/families.md)

These were separate read-only AI reviews. They provide internal checks of the ordinary argument and its formal scope. They are not external peer review.

## Starting argument and negative tests

The [minimal-map investigation](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/84) used the active trigger family and diagonal application to show how the range of a missing map constrains the number of different active sets. The proof in [A024](../research/approaches/A024.md) goes further by applying an arbitrary monotone extensive assignment before joining the step codes. Its lower bound concerns the minimum over all assignments.

The [construction reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/88) accepted equality of the minima and the product test. There are three distinctions.

1. An upper bound on a proper set of codes need not give one for their triggers. The family of faces must remain arbitrary. The tuple of singleton inputs from Example 1.3 passes, even though deleting the first label leaves an unbounded pair. The C013 test requiring every deletion to leave a bound cannot be reused unchanged.
2. A family of preserving maps with pointwise bounds may lack a preserving upper map. On two labels take the maps sending (U,B) to (∅, U ∩ {i}) for i equal to each label. These preserve the test by bounded range. Their pointwise join is the failing transfer. Downward closure rules out a preserving upper map. [The formal join](../standalone/FamilyArrow.lean#L44) uses a bound inside the function order. [Direct tests](../results/family_control.py) reproduce both cases.
3. Simply deleting a label at fixed rank can leave a full output on the smaller label set. In Proposition 4.1 the retained labels fit in no output. In Theorem 4.2 we reduce rank, first adjoining the label i to every input. Every selected output contains i and omits another label. Deleting i preserves properness. The empty-input value was never selected.

The suggestion to change the positive dependent-if branch to `dite_eq_right` was incorrect. [The code](../standalone/FamilyGround.lean#L36) uses `dite_eq_left` with the proof of membership. Lean 4.36.0 accepted it in a clean checkout.

## Formal statements

The [declaration reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/90) found no defect in extraction, the two inequalities, the lifted test failure, or the limit and term construction. The reader checked [compact stabilization](../standalone/FamilyExtract.lean#L49), the [upper joins](../standalone/FamilyExtract.lean#L73), the [threshold](../standalone/FamilyResult.lean#L41) including zero, padding and predecessor, and the occurrence of every assumption.

Two scope cautions warranted explicit answers.

- The existential statements quantify over `Type`, which suffices for the finite-stage examples. [Extraction](../standalone/FamilyExtract.lean#L123) works for any `Type u`. Directed families in `Complete`, `Cont` and `Compact` can be reindexed by their images within that universe, with the same upper bounds and compactness witnesses. The suggestion that no larger-index continuity lemma existed overlooked [Cont.lim](../standalone/Order.lean#L49), using exactly this reduction. For compactness this observation is an ordinary argument.
- The formal action has separately continuous rows and columns as in C017. Section 1 now proves joint continuity for arbitrary directed families of pairs by cofinality of diagonal evaluations. The model has βη soundness. The original closed-theory exclusions use a separate proof.

## Independent paper reading

The [paper reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/93) used the original question and the first manuscript, SHA-256 `d011443903eb537c8b355683d4cbab8e4d7302fca33a69f9ca01e5d057654b47`, before seeing any formalization or earlier review. The reader recovered the two inequalities, the finite decision argument and the least-rank implication. Acceptance of the construction was conditional on expanding several compressed steps.

[The revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/e7be60f38001c65f3813c8864cfc321efb4cf84d) explains how both links preserve upper maps and the relation, how sections act on coordinates, how finite evaluations project, and how the diagonal supremum is taken. It states the precise parameter induction for abstractions and gives the upper environment on each face. It spells out the restricted family, the omitted value in the rank drop, and the separate scope of the original problem.

On re-reading the revision the independent reader accepted the diagonal, links, sections, exact projection, abstraction and finite reduction. Two further clarifications were requested about restriction. [The resulting edit](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/f13922ff75cc8fff629d27e8f9fdf35056fc200c) keeps V unchanged when taking the uniform subfamily at the start of Theorem 4.2. It then explicitly uses a minimal uncovered set in Remark 4.3 when changing the label set. The only theorem proved here about first failures concerns the C017 class assuming R(2). Joint continuity follows on paper. The universal numerical inequality is a separate open problem.
