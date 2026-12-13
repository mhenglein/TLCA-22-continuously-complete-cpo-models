# Independent readings of the complementary pair argument

13 December 2026 · [Reviewed draft](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/693afa7418bd942f5a2280e6c6c54e46b87439dc/research/claims/C016.tex) · [Proof](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/2796b6064d5a2c5766bdb945ae3014914d5d45b3/standalone) · [Final text](../research/claims/C016.tex)

These are independent internal AI readings requested by the project. The readers had no write access to the results. They did not conduct external peer review.

## Mathematical reconstruction

[First reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/74). The reader began with the original question and C016, then used C014 to reconstruct the finite reduction. No Lean or previous review was used. The reader verified that choosing one of two retained labels in a tie gives a tournament. Two witnesses against complementary sides would lose to one another. If two good sets have equal images, the alternating wins produce two distinct labels on the same side of their difference, contradicting retention. The count follows because a nonempty ground set has no self-complementary subset. The three-cycle has three good pairs and the full set. Removing one fixed element attains the bound, and adjoining one attains the corresponding proper-output bound.

The reader checked the 8 to 30 arithmetic and both triple examples. No mathematical error was found. Three requests for clarity concerned the hypotheses of the proposition, the singleton and empty supports, and the domain of the triple choices. The revised proof now states the inherited hypotheses, shows incomparability using each omitted label, explains the empty support and spells out the three-element domain. The integrator checked the patch against the proof and inspected all four rendered pages. The bibliography follows the text on its own page.

## Formal reading

[Second reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/75). The source reading covered the paper, imported definitions, relative complement in a list, the choice function, output covers, order assumptions, source links and all eleven new axiom lists. The declaration is `Spectrum.Tournament.half`. Its predicate arguments are ambient. Recovery gives agreement on the finite list. The proof uses a distinguished label to recover each subset of the tail, even when the chosen complement contains ambient points. Interchanging labels preserves the pair predicate, hence also the chosen element. No choice of continuous representatives occurs.

The table count only needs the order and table data. The application uses the C014 domain hypotheses. Arbitrary directed subsets can be indexed by their own subtype. Weakening the finite bound from list length to N is an arithmetic step in the paper. The set corollary is stated on paper, with the corresponding table calculation checked directly. The reader checked the export roots against the recorded audit without running a second build.

The reader objected that two vertices described as losing to one another would force both orientations. Either formulation is contradictory. The final text states the two failures to beat a member directly, so neither endpoint can be chosen. The proof now also spells out why a label below the empty entry would lie below all others. The reader saw pending review and registry links during drafting. These are included in the release checks. No unresolved logical or scope objection remains.

## Limits

The [approach record](../research/approaches/A021.md) records the two exploratory readings [on Boolean maps](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/72) and [on incidences](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/73). We rechecked the triple example by a direct enumeration and the arity bounds by the label-extension argument. We did not rely on the exploratory searches. The [full classification](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/57) stays open.
