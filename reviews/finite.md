# C010 review

13 December 2026 · [Paper](../research/claims/C010.md) · [Proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/3a6a882898d3d6a6b7d628375cb7c534ff51ad36/standalone) · [Replay](../results/finite.md)

## Definitions and dependencies

The [Lean reviewer](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/33) read the draft against the formal definitions, proofs, controls and audit script at `3a6a882898d3d6a6b7d628375cb7c534ff51ad36` without building. No proof defect found. The independent reader checked occurrence versus list membership, the seven distinct witnesses, deletion of an actual maximum, continuity only on the image, all three selector cases and diagonal application. The C009 instance fails the hypothesis at three and fails the conclusion at six. Bottom is a genuine constant homomorphism.

The reader flagged four limits. Pointwise order reflection in the stated specialization is stronger than extensionality alone. Direct comparison of arbitrary codes needs reflection. In the general proof, comparison is between normalized codes. The Action fields require separate continuity. Nothing gives a seven-output model. Pages 1 and 2 distinguish raw reflection from ordered normalization. Page 3 states the remaining model problem. The proof of Theorem 2 takes Binary, which quantifies over lower predicates closed under existing directed suprema and over comparable outputs. Only the principal lower predicates with outputs 0,z are used.

## Source comparison

The [source reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/32) found the binary-cut argument in Manzonetto and Salibra. We read back the displayed function and the calculation on PDF p. 25. The two evaluations there appear in reverse order. The formal argument uses the direction in the function definition. Page 3 credits their argument. [Notes and limits](../sources/finite.md) distinguish prior results, the restricted proof and the application to C009. No priority claim for the three-to-six implication.

## Reconstruction before reading Lean

The [mathematical reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/34) read the problem, C010 and C009, without code, prior reviews or working notes. The first reconstruction extracted d,e,g from failures at (a,b), (a,c), (b,a), checked the crossing out of B, used attainment to transfer continuity and evaluated all three selector branches. It recovered the collision proof and the surjective consequence. No counterexample found. External attribution was outside that reading.

On the seven-point example the reader computed the overlap as the empty set and the singletons 1 and 2. Deleting the singleton 2 leaves the empty set and the singleton 1 in the overlap. The reader objected that this deletion also destroys the meet of {1,2} and {2,3}. In the remaining order their only common lower bound is the empty set, hence that is their meet. The deletion changes the meet, so the inclusion does fail to preserve it. In any event, the argument takes meets in the carrier. A range need not be closed under them. We retained the example, specified its role, wrote out the union defining B and clarified unboundedness in D. The proof did not change.

The independent reviewers performed internal checks. They did not certify priority, run the kernels or verify a seven-output model. The integrator inspected the revised text, declarations and controls, and ran [both replays](../results/finite.md). No remaining mathematical objection was identified in the reviewed scope.
