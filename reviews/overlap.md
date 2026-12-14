# Review of the interval argument

14 December 2026 · [C025](../research/claims/C025.md) · [A032](../research/approaches/A032.md) · [Verification](../results/overlap.md)

These were independent internal AI readings. The lead integrated the changes and checked the final deltas. There was no outside review.

## Mathematical reading

[Reader 143](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/143) read the problem, the mathematical assignment of C018 and the [paper with the added boundary conditions](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/6e325d99709190b742ad602b49cf5619d53cf86a) before any Lean sources or earlier reviews. The reader reconstructed the tag argument and verified the directed counterexample. At missing sets {(0,{2}),(1,{3})} and {(2,∅),(3,∅)}, the two aggregate conditions hold but neither label in the first set holds both required tags. The count uses the implication from a witnessing survivor. Reversing it would be unjustified.

In a forced tree, each negative ancestor and positive descendant require both inclusion of the ancestor's tag below and exclusion of the descendant's tag above. The two tags differ. Two incomparable questions are separated by the first split in their paths. For the converse, the budget at depth j is at most 2^(h−j−1)−1+j. Its consecutive differences are nonpositive. Repeated tags in arbitrary inputs do not weaken this tree constraint.

The reader asked for the precise singleton choice in §5. Choosing an arbitrary member of the input would not suffice. The [revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/69cc4853ecabb094acc8feaff2deccf3fb395429) defines the unmodified product J₀, specifies a member of its output at size d+1, and leaves all unlisted inputs unchanged. Two spare omissions exclude the fixed coatoms, and at most two further groups encode all patterns on k old observations. The new bits vary independently, giving at least 2^K outputs. The reset acts only below these witnesses. The reader also requested the explicit loss identity, omission of tag zero in the worked example, fixed observations after truncation, the product rank and separation of 108 from the conjectured 127. All appear in the revised text.

## Formal and source reading

[Reader 142](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/142) compared [97b5a00](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/97b5a00f406cbd18f90c8e307a06c4434c43b93c) to C018 and C019, then checked the paper, audit and controls. No mathematical error was found in the formal argument. The reviewer identified several important interfaces.

- The formal label uses a predicate with a list witnessing its size. The output only tests membership. Choose a repetition-free list to pass from omission cardinality to the length bound in [survivor](../standalone/IntervalCode.lean#L204). [Packing](../standalone/IntervalCode.lean#L268) requires coverage of the entire symbol alphabet. The 65,281 objects are symbols. Each label is a pair.
- The [rank-256 theorem](../standalone/IntervalCode.lean#L319) proves the short-list assertion and the comparison against 2^256. The lower loss witness and the pattern construction are separate declarations. The map on a finite power set, the change of rank in §5 and the equivalence for point covers in §6 use ordinary mathematics. No domain-theoretic implication was added in Lean.
- A supplemental reading of §5 confirmed the greedy count of available witnesses for r≥5. The maximum empty-input size of H′ does not by itself imply vanishing on the whole lower region. J imposes that as a separate change. The argument now gives the monotonicity reason for the singleton rule and states t≤m≤2^t in the packing ratio. The cap applies only to J, not as an extra premise on H′.

## Direct and indirect estimates

Both readers flagged a possible missing summand in the displayed numerical estimate. The proof in [Lemma 3.2](../research/claims/C025.pdf#page=3) applies **directly** to all rows, even one carrying both marks. It gives ν≤B₁₆. The earlier comparison ν≤L(n)+n counts the exceptional rows separately and would need an additional check. The [first edit](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/d9e060190cf96e74f3596a7e78733beb7eb6b552) makes the direct implication explicit. The final article also includes the indirect slack. Subtracting B₁₆+65,281 from 2^137 gives 54,262,583,781,405,049,488,297,672,090,874,810,533,090. Check the [recurrence](../results/overlap_control.py) in integers. No inequality or proof source was weakened.

The lead inspected the changes against the two readings and reran the affected checks. The [check record](../results/overlap.md) and this review supply the files still missing at the first reading. No unresolved objection to the stated scope remains. Fractional covers, the numerical conjecture and actual first missing sizes beyond the established gaps remain open.
