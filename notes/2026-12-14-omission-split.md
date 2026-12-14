# Can deleting a set of labels prove the bound?

14 December 2026 · Working proof for [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174)

## Proposed induction and outcome

For an increasing contraction H on m labels, count all N distinct outputs, including the empty one. Write k=m−d when H loses at most d labels from each input. Say an output **requires** i if every input giving it contains i. Every output containing i requires i. The converse can fail. Restricting H to inputs avoiding i loses precisely the outputs requiring i. So if some i is required by at least N/2 outputs, the smaller rank bound 2^(k−1) on that restriction proves N ≥ 2^k. This offers more flexibility than requiring i to occur in half the outputs.

More generally let N(W) count the distinct outputs on inputs disjoint from W. If 0 < |W| < k and N(W) ≤ N/2^|W|, then the bound at rank k−|W| proves the bound at rank k. The restriction still loses at most d labels, and the same reasoning works when the number of available labels equals the rank.

**Even this test fails simultaneously for all sufficiently small nonempty sets W.** For **any** prescribed d=d(k) tending to infinity with d=o(k), at all sufficiently large k there are assignments satisfying all three [C030, Definition 1.1](../research/claims/C030.tex) conditions, with

    2^k < N ≤ 2^k (1 + 2^(−Ω(d))),

for which, writing t=⌊d/130560⌋, we have

    N(W) > N / 2^|W|     whenever 1 ≤ |W| ≤ t.

In particular every single deletion retains strictly more than half the outputs. Here H is the complement of the assignment extended by the full value, so H vanishes on inputs of size at most d. In fact even among proper assignment values more than half can still be obtained on inputs containing i, for every i. These examples obey the absolute target of C030. They disprove a strengthening, leaving open the absolute count and its model consequence.

## Two ordered rules

Use r=512t, t=⌊d/130560⌋, g=⌊√d⌋ and r pairs on 2r old labels K. Group consecutive pairs into r/2 blocks of four. Within a block number the labels cyclically 0 to 3 with opposite labels paired. A pair is complete if both of its labels are in the input. Let j count all complete pairs.

The larger rule returns the union of the complete pairs. The smaller rule works blockwise. Return nothing on inputs of at most two in that block, the successor of the missing label on a triple, and all four on a full block. Both rules preserve inclusions and lose at most two per block. The smaller returns only elements of complete pairs. For b between 1 and r let H_b use the smaller rule for j ≤ b and the larger one otherwise. This is again increasing and loses at most r. Reset it to empty on inputs of size at most r. Complement to obtain an assignment on inputs of size below r.

No free set of size r−g exists if b ≥ g+1. Otherwise its complement X has size r+g and every outside label survives upon adjunction. Every pair must meet X since only labels in complete pairs can survive. Thus j=g. Some block has no complete pair because g<r/2. Its two missing labels cannot both survive their separate additions. Each addition leaves the smaller rule in force, and the two missing labels cannot be each other's successor. This is a contradiction. The test passes to larger sets by downward heredity of freeness.

## Counts and input witnesses

Write L_b for the number of *nonempty* outputs from the smaller rule in H_b. In each block its choices are empty, four possible singletons or a full block, requiring at least 0, 1 or 2 complete pairs respectively. An empty block can use more than its minimum. Every nonempty pattern of cost j ≤ b occurs. Use the prescribed triples and full blocks, and one member of each pair in every empty block. This uses r+j labels, so survives the reset and leaves a complementary assignment input of size r−j. Thus

    L_b = sum of coefficients in degrees 1 through b of (1+4z+z²)^(r/2).

Every union of j>b pairs also occurs, by taking one member of each remaining pair. The two lists are disjoint. A small pattern that is a union of pairs can use only full and empty blocks, so it contains at most b pairs. Thus the exact number of proper old assignment values is

    2^r − B_b + L_b,   B_b = sum_{j=0}^b binom(r,j).

Use b₁=⌊23r/100⌋ and b₀=g+1=o(r). The first choice yields

    2^(.95r) < L_{b₁} < 2^(.98r)   for large r.

For the lower bound use binom(r/2,b₁) 4^b₁, whose logarithm divided by r tends to H₂(.46)/2+.46 > .95 by the binomial estimate, with H₂ the binary entropy function. For the upper bound evaluate at z=1/5 to obtain (46/25)^(r/2) 5^b₁, with exponent below .98r. Also B_{b₁} ≤ 2^(.8r) eventually by H₂(.23)<.8, and L_{b₀}+B_{b₀}=2^o(r) by the same estimates. In particular L_t ≤ 2^(.1r) eventually, by bounding the number of nonempty blocks by t and allowing five choices per such block.

## Restoring the boundaries

Apply [C030, Lemma 2.1](../research/claims/C030.tex) with ℓ=1, m₀=r+d, to both old assignments. Use the very same sets and insertion choices. All its size requirements hold eventually since 255r ≤ d < 255r+130560. On the extensive side the b₁ assignment is pointwise larger than or equal to the b₀ assignment. The change preserves this order since the exceptional rules are identical. At most E=2^(.9375r) extra proper values occur in each.

We need a little more from the retention argument. Write D=V₀∖K. If an old assignment witness U ⊆ K has size below r and we want to include prescribed labels P ⊆ D with |P| ≤ t and |U|+|P| < r, the ordinary enlarged value D ∪ C(U) is still realized. Use U ∪ P if |U| > 34t. It has more than t labels outside every special set, all of which lie in D. Otherwise also add 34t+1 reserved letters of D. Now at least 34t+1 labels are outside every special set, and 69t+1 < r. In both cases the input stays short.

Let Q_h count all values of the extended assignment on V₀ for b_h, h=0,1, including its full value. Then

    2^r − B_{b_h} + L_{b_h} ≤ Q_h ≤ 2^r + L_{b_h} + E + 1.

Hence Q₁ exceeds Q₀ by at least (1−o(1))L_{b₁}.

## Making the remaining labels matter

Let J be the remaining s=k−r labels. On a short input with new part A ⊆ J return A together with the extended old assignment on its old part, choosing h=1 for |A| ≥ ⌈s/2⌉ and h=0 otherwise. The order of the two rules proves monotonicity. Properness follows since a full output requires all s labels and at least r old ones. The small inputs are fixed. The proof of [C030, Theorem 1.2](../research/claims/C030.tex) still supplies forced complements. For a nonempty old part of the desired omission use its witness from the change, and otherwise use any r old labels. Use all new labels except those to omit. Deleting either of two present new labels preserves the chosen rule h=1 since s−t−1 > s/2 eventually. The two values already have the desired union. Any free set of size k−g contains at least r−g old labels. Test deletions from r−g of them with new input empty. Freeness would pass to that subset, contrary to the old b₀ bound and the free-set transfer in Lemma 2.1 (r−g>34t+2).

On extending by the full value, every A gives exactly Q_h different outputs with that new part. For proper old values take a short old witness. For the full old value take r old labels, using the extended top if A=J. Write θ for the fraction of all A using h=1. We have θ ≥ 1/2, so

    N / 2^s = θQ₁ + (1−θ)Q₀ = 2^r + (θ+o(1)) L_{b₁}.

This proves the two-sided estimate since r grows linearly in d.

## Counting after simultaneous deletions

In assignment notation N(W) counts the distinct extended values with a witness **containing** W. Split W into u labels from V₀ and f from J. For A containing the f required labels, let θ′ be the fraction using h=1. Then θ′ ≥ θ by adding the required labels to a uniform random subset. The inequality is strict for f>0 since forcing just one of them already increases the probability by

    binom(s−1,⌈s/2⌉−1) / 2^s.

When u=0 we have N(W)/2^(s−f) = θ′Q₁+(1−θ′)Q₀. This beats N/2^s by that strictness and Q₁>Q₀. The unnormalized difference N(W)−N/2^f even tends to infinity uniformly since f ≤ t, s−t→∞, t=o(s) and the central binomial coefficient is at least 2^(s−1)/s.

Suppose 1 ≤ u ≤ t. For either rule consider unions of j>b₁ pairs avoiding all pairs touched by the u required labels. There are at least 2^(r−u)−B_{b₁} choices. In the complementary contraction witness described above we may remove any prescribed K labels in unselected pairs. No complete pair is affected. The witness size remains above r since j>t. Equivalently the old assignment witness can include all required K labels and still have room for the required D labels. The retention argument applies.

In the h=1 branch we may also use every small pattern of cost t<j≤b₁ whose nonempty blocks avoid the blocks touched by W. In each empty block choose one member per pair and then drop any required K labels. Its output remains empty. This cannot create a complete pair and does not change the cost. Again r−j+u<r leaves room for all required labels in the assignment witness. The extra values are distinct from the preceding unions.

Among the L_{b₁}−L_t small patterns of these costs, at least a fraction .53^u avoid the touched blocks. Indeed, at a fixed number a of nonempty blocks their locations are uniform by symmetry. For l ≤ u prescribed blocks the probability of avoiding them is

    product over 0 ≤ z < l of (1−a/(r/2−z)) ≥ .53^u,

since a ≤ b₁ and t=r/512. Combining the two branches yields

    N(W) / 2^(s−f) ≥ 2^(r−u) − B_{b₁} + θ′ .53^u (L_{b₁}−L_t).

Multiplying by 2^u, the error 2^u B_{b₁} is o(L_{b₁}). The positive term is at least 1.06 θ (L_{b₁}−L_t). This strictly exceeds the needed excess (θ+o(1))L_{b₁}, uniformly. The gap after undoing the normalization tends to infinity. Removing the single full value therefore still leaves strictly more than (N−1)/2^|W| proper values attainable on inputs containing W. Taking singletons gives the claim about required labels.

This refutes the proposed induction even for near equality and the sparse excess in C030. It does not produce fewer than 2^k outputs. Choosing any 2^k−1 proper values and applying C030, Lemma 3.2, gives the asymptotic absolute interior omission estimate there. For the model statement it is the minimum over all assignments on a family that matters, by [C018, Theorem 4.2](../research/claims/C018.tex).
