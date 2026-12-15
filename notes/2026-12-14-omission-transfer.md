# A small-excess test for arbitrary interval covers

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof

Let H be an increasing contraction on m labels losing at most d, with k=m−d≥1. A fractional cover assigns nonnegative masses to points Z⊆V so that each [H(X),X] has mass at least one. A point containing i counts as an omission of i after complementation.

**Theorem.** Let F require total cover mass at least 2^k for every such H and every rank. Fix any sequence d=d(k) tending to infinity with d=o(k), and take q as in the [single-winner theorem](2026-12-14-omission-winners.md#result). Then F is equivalent to the following test for arbitrarily large k.

* Use only unions of single winners on the (d+1)-sets with the three conditions of [C030](../research/claims/C030.md) and at least q pairwise disjoint d-set witnesses per label. Write t=⌊d/130560⌋.
* For **every** fractional cover there must be some label i for which the points containing i of sizes strictly between t+1 and m−34t have total mass at least 2^(k−√d).

The same equivalence holds with just integral point covers in the test or with the total mass bound 2^(k−o(d)) in place of the one-label test. In particular one can take d=⌈log₂ k⌉ and q=⌊(m−1)/d⌋, the maximum possible number of disjoint witnesses per label. This reduces the stronger cover question of [C025](../research/claims/C025.md). F implies the uniform image conjecture by placing unit mass on each distinct actual output. The reverse implication has not been established.

## From F to omissions

Cap each point mass at one. This still covers every interval. If F holds, the resulting mass is at least 2^k. All but o(2^k) of this much mass is on points with size between m/4 and 3m/4. Indeed the number outside is at most 2·(4/3)^m 3^(m/4) by the binomial theorem, which is exponentially small relative to 2^k since d=o(k). The band lies strictly inside the required limits eventually. Averaging over labels gives a label of mass at least (1/4−o(1))2^k there, as required.

## From a failure to restricted failures

If F fails, the [power argument in C025](../research/claims/C025.tex) gives a fixed increasing contraction of rank a and loss bound b with an **integral** point cover of size N<2^a. Indeed product weights on h copies have total W^h for some W<2^a. Sampling O(h) batches of ⌈W^h⌉ points from the normalized weights hits all intervals with positive probability by a union bound over 2^(h(a₀+b₀)) inputs, where a₀+b₀ is the original number of labels. Both a and b are positive as the endpoints cannot fail.

Follow the [old-label construction](2026-12-14-omission-winners.md#old-labels) with r=512t. Put l=⌊r/max(a,b)⌋, take l copies of the fixed contraction and pad with r−la identity bits and r−lb unused bits. This gives H₀ on a core K of size 2r with loss at most r. It has an integral point cover of size at most

    W₀ = 2^r (N/2^a)^l ≤ 2^(r−c₀d)

for some c₀>0 and all large k. The product cover works by taking arbitrary values on the identity bits and the empty point on unused bits. There cannot be a good set G of size r+⌊√d⌋, since holding G present and varying its complement gives 2^(r−⌊√d⌋) disjoint intervals. Each outsider survives whenever selected on this section, so two different selections force different point bits. This supplies the exact premise of the winner construction without assuming that the actual image of H₀ is small.

Use that construction unchanged, with old labels O=K∪D including the unused added labels D of size d−r, and new labels J of size k−r. It supplies the three boundary properties and the disjoint witnesses. For every Y⊆J put

    E(Y)=I(Y∩F₀) ∪ L(Y∩A),

using F₀ for the region denoted F in the [counting argument](2026-12-14-omission-winners.md#counting-including-the-exceptional-inputs). Its two moment estimates and independence on disjoint regions give

    E_Y 2^|E(Y)| ≤ 2^o(d)    for uniform Y⊆J.

For every X with X∩J=Y all old winners are in H₀(X∩K)∪(E(Y)∩X). This holds **even with few selected labels in the encoding region B**. In the [five rules](2026-12-14-omission-winners.md#one-winner-on-every-d1-set), rules 1 and 2 can add old labels only in I and L respectively. Rule 3 adds none. Rules 4 and 5 can give old labels only in H₀(X∩K) by monotonicity. We need only this upper inclusion.

For each old cover point Z on K take the points

    Z ∪ Y ∪ P,     P⊆E(Y).

For any X choose Z from the interval on its core input and P=E(Y)∩X. The new point contains H(X) and lies inside X. The total number of points, even before identifying repetitions, is bounded by

    W₀ ∑_{Y⊆J} 2^|E(Y)| ≤ 2^(k−c₀d+o(d)).

The same lifting works with fractional weights by copying the original weight on each extension. No exceptional input count is needed. These integral covers at every sufficiently large k fail both proposed tests. This proves the equivalences.

## A sufficient question about completions

With one winner w per (d+1)-set, let U(S) consist of the winners on all (d+1)-sets disjoint from S. For |S|<k, this is precisely the union of the available responses at a missing position in the [completion formulation](2026-12-14-omission-vary.md). Use V at every position and place the labels of S in different positions. Choose as response the winner on any (d+1)-set avoiding the other positions, using their full complement when they hold k−1 distinct labels. Every eligible winning set can be obtained by filling out the complement of that set, and no other winner can arise.

Can one put nonnegative weights λ(S) on those short inputs of total at least 2^(k−o(d)) such that for each Y⊆V,

    ∑_{S⊆Y, U(S)∩Y=∅} λ(S) ≤ 1 ?

Here only short S are summed. This is fractional packing on the intervals indexed by X=V−S after complementing points. It suffices to handle the restricted class above at arbitrarily large ranks. Summing against any point cover gives the desired total bound. Thus a positive answer would settle the spectrum. Conversely a failure of F would only give small covers, which may choose points inconsistently at comparable inputs. It would leave the existence of an undersized monotone assignment to be tested separately.

## Checks and limits

[Code](../results/omission_rank_transfer.py) · [Transcript](../results/omission_rank_transfer.txt). Run `python3 -B results/omission_rank_transfer.py` with assertions enabled under Python 3.11 or later. This tests the interval inclusion for every set of extra old labels on a three-label core with one additional old label and two new labels. It averages the actual and identity covers in half units for all eight tournaments. The test uses the largest permitted lower endpoint in the lifted interval and also checks capping. The large construction and the use of C025 are ordinary proofs. No failure of F or of the model conjecture is asserted.
