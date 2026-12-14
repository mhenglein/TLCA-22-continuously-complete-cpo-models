# Internal readings of counting omissions

14 December 2026 · [C030](../research/claims/C030.md) · [A038](../research/approaches/A038.md) · [Checks](../results/avoidance.md)

Two AI readers worked independently on a clean, frozen copy of [fff8462](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/fff8462186542101c112a142c9c054e6c18331bd). Neither was a writer. The following summarizes the findings and their disposition. These are internal checks.

## Mathematical reading

[Issue 178](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/178). The first reader reconstructed the argument from the problem and paper before consulting earlier results, without opening Lean. They checked the binomial exponents, agreement probability, contribution of the additional values, rank and label counts, omission threshold, free-set loss, the full-value correction and both quantifier directions. They also checked the six-label image and the 624 values and 300 omissions of the square, including each forced union.

- The reader wanted the inequality for persistent insertions and the reason two identity coordinates remain. [945a881](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/945a88129bd2f53874faa29d6304d9eff7ad6681) gives |S′ ∖ W| ≤ (r−1)−(|W|−1) = |T| when S′ still contains the triggering subset, and k−r−|T ∖ V₀| ≥ k−r−t ≥ 2 eventually. The reader confirmed these clarifications suffice.
- They initially challenged [C018, Lemma 2.1](../research/claims/C018.tex#L140). The finite joins give p ≤ SdI. Monotonicity in the first argument then gives pt ≤ (SdI)t = (dt)t = qt ≤ K(f(t))t = f(t). The reader withdrew the objection after rechecking this chain. No edit to the earlier article was needed.
- The reader emphasized the distinction between finite failures and exact closed theories. Section 1.1 gives the additional domain and algebra assumptions. Neither example supplies an excluded first failure.

## Source and formal reading

[Issue 179](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/179). The second reader checked the model scope, formal source, checker and evidence. They found an ambiguity in the step from a word to a witness. A requested omission set T can contain old labels, reserved letters or other letters absent from the word. The phrase about removing every letter in T could demand deleting letters that the word never contained.

For the selected word B, delete only its intersection with T first. The remaining r−|B ∩ T| positions suffice to delete another |T|−|B ∩ T| since r ≥ |T|. Deleting positions cannot enlarge an intersection. The reader accepted the explicit replacement. [The revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/045d7f7094435a5f0bfdfe05147a8ad366adb0f2) states it and links [a new control](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/92d5b93ba524b9221c071c174c7f5535cbaf6580) checking all nine intersection sizes and target size combinations across 36,800 pairs.

The second reader confirmed the audit policy and the limits of the verification. The Lean proof assumes valid sites and an ordinary assignment with the specified properties. It does not supply the codes, numerical estimates, product or spectrum reduction. The affine test visits selected inputs. The reader also noted the missing registry entry in the frozen manuscript commit. The integration adds A038 and C030 and regenerates the index.

## Disposition

I compared the patches with the frozen article, checked both fixes, rebuilt the PDF and source package and inspected the changed pages. The controls and paper expose the distinction between a bound on the image and frequencies relative to its actual size. No unresolved objection to the two reductions remains from these readings. Neither reader checked the full classification, which remains open.
