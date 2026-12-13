# Direct proof verification

13 December 2026 · [proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/a25ef6824133aaacd3da02e9fbb1186478b7ca49) · [clean replay](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/actions/runs/49047214120) · [review](../reviews/direct.md)

Both the direct and original proofs are in the export. Lean 4.36.0 compiled the direct module, checked the excluded names in a separate environment and compiled the two corollaries on the given interpretation. All 27 exact axiom checks passed. The fresh Lean kernel accepted the export. Nanoda checked 6,062 declarations with no errors. SHA-256 of this export was `1bda4fdcb3bef4d36588f39f58da463cacad3e0f28365135197cf62e5f5ec9d8`. The eight added roots use only propext, Classical.choice and Quot.sound. See [how to reproduce](../formal/README.md).

## What improved?

The [direct module](../formal/Direct.lean) reaches the same equation in 372 lines. At [Peng's pinned revision](https://github.com/Galuisss/scott-models-and-the-complexity-of-the-omega-rule/tree/f4a96633fa508340a7f4743853e9401095ad109d/Scott), Points (242), MaxIdeal (158), Max (79) and Minimum (103) total 582 lines. These are physical line counts including comments and whitespace, excluding shared imports. The tasks differ. Peng also establishes reusable abstract lattice facts and a minimum theorem. The direct module adds relative primality and a meet shortcut. The smaller file alone does not imply less total verification work. Checking both proofs increases the total export size.

The substantive simplification is the absence of the principal complete lattice, its function-space adjunction and the transfer to ambient compactness. [Imports.lean](../formal/Imports.lean) checks that the earlier compact separator, compact test, maximum and two final equation declarations are unavailable to this proof. The wrapper later imports all of Scott to use its representability theorem. See [C002](../research/claims/C002.md) for the exact common dependencies and the restriction to core joins.
