# Independent readings of C011

13 December 2026 · [Paper](../research/claims/C011.md) · [Proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/2049ab056a9b87a7cc271fe22b39f08f2d026f3b/standalone) · [Verification](../results/cubes.md)

## First mathematical reconstruction

The [fresh reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/42) read the original problem and the paper before opening any Lean, earlier working notes or reviews. The reconstruction distinguished two uses of boundedness. A common bound on the step codes gives a join and the pointwise test using its meet with a constant code. If every finite family of codes were bounded, finite joins would have a directed supremum giving that common bound. The reader then minimized first the code family and then its triggers, recovered the two continuous splittings, checked why the outside condition is needed, and derived the diagonal contradiction and exact output count.

The reader objected to treating order reflection as automatic for general nonextensional λ-models. We agree on the limit. The theorem already assumed it, and the current text explicitly says it is extra. A pointwise order between two rows need not compare arbitrary representatives without it. Compactness of codes and both domination arguments use it. No extension to arbitrary nonextensional representations is claimed. The added algebraicity and bounded completeness are also part of the theorem. These are follow-up questions separate from the original closed-theory problem.

The reader asked what choice of representatives was needed. The family in Lean consists of all valid triples (trigger, output, code). Existence supplies any needed triple directly. In addition, reflection makes codes unique. We clarified this in the paper. The development uses classical choice elsewhere, including to define joins. No continuous selection is assumed.

The reader described the illustration as a three-index example. The ambient family has three indices, with two retained. Thus the source order has seven points but the truncated cube in the example has three. The extra outside condition prevents the input {1,2} from projecting to the forbidden top. The revised text labels both sizes explicitly. No counterexample to either theorem was found at its stated scope.

## Formal reconstruction

The [formal reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/41) read the two draft pages and all seven modules at `2049ab056a9b87a7cc271fe22b39f08f2d026f3b`. The review found no reversal of step order, no confusion of code and trigger indices, and no hidden separability assumption. It confirmed finite simultaneous detection, continuity of the embedding by attainment, both one-sided inverses and the lower cardinality bound by projecting a covering list. It checked that n-coherence supplies a finite failure directly, the diagonal is applied at each selected trigger, and the control refers to the actual C009 carrier. Both readers worked without building. The integrator checked the edits against the unchanged declarations and ran the kernels.

## Sources and limits

The [source reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/40) identified the established domain results on cubes, consistency and step functions. Pointers were checked against the author PDFs and corrected to PDF p. 5 for compact steps and for the Honsell–Plotkin retract definition. [Source record](../sources/cubes.md). No priority claim. The proof does not establish that every smallest missing size is a cube size. The n = 3 example is a subsequent task.
