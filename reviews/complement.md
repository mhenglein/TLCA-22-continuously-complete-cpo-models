# Independent internal readings of the shared-output count

13 December 2026 · [C021](../research/claims/C021.pdf) · [LaTeX](../research/claims/C021.tex) · [Controls and checks](../results/complement.md) · [Issue 113](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/113)

These are independent AI readings within the project. They are not external peer review. The lead records the reasoning and the objections separately. The [first outline](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/113#issuecomment-7682542810) used the base [c4a2123](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/c4a2123a04245d90cae3968cd3f29b94f262cba3). The [first manuscript](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/8d2c3d1e31927d286cfb6fba6b7e507d58352a0f) was revised at [618317c](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/618317c4ddf772fa9c64d189e853101f607259b1).

## Local counts

[Reader 114](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/114) started with the finite problem and the outline, then checked the ordinary bounds in C017 and C020, without Lean or the other reviews. The two main families at a largest pair have different traces or different membership of h. The further family contains h and misses y. The reader checked the projected one-extra-label argument, including the case when the projection stays proper on the last layer. It gives four further values at rank six and 2^(k−4) in general.

The reader recovered the omission sets by varying representatives and verified that a unique output must miss the full union of possible omissions at absent classes. A single varying class would allow a last choice, producing a free transversal. Counting the two distinguished classes gave the same F, including the possibility of more than one output at a chosen family. The case r ≥ 7 requires the refined 15 and 24 counts in C017 §5. Its earlier 14 and 23 counts would be insufficient.

The reader reserved judgment on the global step. It needed a proof that seven further charges at other endpoints are distinct, that a selected block position at a nonendpoint needs two smaller blocks, and that unused positions are charged separately. In the revision, §4 chooses a partner for each distinct value and identifies the positions by both their partner and value. The selection following (3) uses at least two different partners of a minimal cover, whose values are incomparable. Only endpoint positions contribute to the sum in (3). Only unselected positions contribute to the unused part of (2). The displayed formula for v and p adds the two disjoint charges.

## Global count

[Reader 115](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/115) recomputed the two scaled margins 12/7 and 1/4. With the weaker ten-quadruple estimate the largest-pair costs exceeded half of each margin, sufficient since there are two endpoints. With one high-cover label at ten labels, 3/5 remains, less than the seven costs of 2/5. The reader verified divisibility, the intersection contradiction and the failure of this calculation to settle 61. Two issues concerned the local bounds.

- The reader first questioned the 16 and 26 counts at six retained partners. A second reading of C017 found 3+13 and 3+23 in its grouping proof and 6+12 and 6+21 otherwise. C021 now gives its own derivation. With exact pair supports the fifteen pairs and at least five additional triple values suffice. The other case counts traces outside a three-element support.
- The reader asked whether the fourth additional output had to occur on an input of size exactly four. The bound uses **through** size four. An earlier value distinct from the three already selected has at least the same weight. The revised §3 specifies this. The [cycle check](../results/complement_control.py) additionally tests every choice of the first three in that example against a separate doubleton extension. The proof does not generalize this check by enumeration.

The reader also verified that the new Lean declarations stop at conditional steps. No complete formal implication through 60 is claimed.
