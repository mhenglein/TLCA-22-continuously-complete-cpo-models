# Independent readings of the bound on labels

13 December 2026 · [Paper, §§5–6](../research/claims/C020.pdf#page=5) · [A027](../research/approaches/A027.md) · [Checks](../results/local-rank.md) · [Earlier readings](private.md)

The lead records these independent internal AI checks. They do not represent outside peer review.

## First mathematical challenge

The [first reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/110) read [the first estimate](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/109#issuecomment-7681632714) against the [previous edition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/beece43a98ca78b96bf1b32af3bd2c4980b80dde). They reconstructed the local support projection, the replacement of the top layer, the charge per chosen incidence and the arithmetic mean inequality. They verified the weaker conclusion m < 2^(k−1)/(2√2−1).

The reader emphasized that the incidence argument needs k ≥ 4, the preceding-rank premise must cover all assignments, and the outer 2m+1 values depend on normalization. The paper applies the result to a first failing rank, necessarily k ≥ 6. Choosing the least number of labels at a fixed budget gives the normalization. The lower estimate for the interior count is allowed to be negative, in which case it gives no information. The sharper additive constant was checked separately.

## Formal reading

The [formal reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/111) checked [the implementation](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/9b4276645dc7cdc6a00dc719a766049c64de16e3) and audit without running Lean. A nonmaximal list has a shorter representative below the last layer. Equal sets in the short domain have the same row. The construction therefore cannot create different enlarged outputs on different lists of the same members. The reader found the proof sound and the audit consistent.

The formal result bounds positions in two lists. Use each label and each distinct interior row once to recover the set inequality. The repeated-input control makes no assertion about uniqueness in these output or label lists. This translation, the projection from pairs and the application of the weighted inequality are ordinary mathematics. The lead verified the compiled theorem independently of this reading.

## Fresh paper reconstruction

The [paper reader](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/112) used the [expanded article](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/1ab31756d5ed22c341c52b5f8f71853c39de5356/research/claims/C020.tex) without proof sources or earlier reviews. They recalculated the five rank-six inequalities, eight numerical rows and boundary case. They checked the local projection, the charge per label and its total for each output, the use of arithmetic and geometric means, and the strict gap 28(√2−1)−10. The integer test at 33 and 34 and the bound at ten labels agree.

They requested explicit properness of the normalized assignment, a description of the private representatives, the split of the 25 and 26 cases, a definition of the budget as an upper bound, and the scope of a negative local estimate. [The edit](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/6a4dd240b3f122cd7cd65f881686e0d3917a44c5) addresses all five. In particular the reason the new value is proper is that it lies inside the old one by extensivity. The argument does not assume singleton normalization before it is proved. The reviewer checked the diff and found no remaining substantive defect. They would prefer shorter TeX lines and a repeated equality in place of “the same holds” in the coatom argument. The implication follows at once from the displayed containment and properness, and the printed lines fit.

The lead separately checked the [supplementary recursion](../research/approaches/A027.md). A value first seen at size t contributes one unit for each intervening cap from t through j−1. Only the residual gap below the pair cap is shared, so none of those units is counted twice. The paper does not depend on this weaker calculation.
