# Fractional covers on the tag examples

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

The [C025 examples](../research/claims/C025.md) rule out counting 2^k disjoint intervals. **Every fractional point cover of those examples still has weight at least 2^k.** Moreover many labels have the [A038](../research/approaches/A038.md) absolute number 2^(k−1) of occurrences, even when occurrences are counted by cover mass. A label prescribed in advance can fail that test. The results include the normalized examples of [C025, Proposition 5.1](../research/claims/C025.pdf#page=4), with the new rank there.

For a contraction H on V write I(X)=[H(X),X]. A fractional point cover assigns nonnegative masses to Y⊆V totaling at least one on each interval. Write q(x) for the mass on points containing x. One unit on each distinct actual output gives such a cover, with q(x) equal to the number of proper assignment values omitting x after taking complements. A fractional packing assigns nonnegative weights to intervals with total at most one through any point. Its total weight bounds the cover from below, by summing the cover inequalities. Repeated occurrences of one interval are added together.

## Rule and conclusion

Put r=k−1≥1. The alphabet D has n=r(r+1)+1 symbols. A label x=(a,A) has tag a∈D and holds a set A of at most r other symbols. Use all such labels. For input V−M let T be the tags in M and U the union of the sets held by labels in M. The output consists of the labels with

    T⊆A,       a∉U.

This gives an increasing contraction. A missing label cannot hold its own tag. When |M|≤r a tag outside T∪U is available since |T∪U|≤r(r+1). With that tag take A=T. Conversely, omitting k distinct tags leaves no survivor. Thus the rank is k. Resetting through size |V|−k keeps all our positive bounds.

Call labels holding r symbols full. With N=n−1, at **each** tag a we have

* mean q(a,A) over the full labels at least 2^r,
* at least binom(N−r,r) of these labels with q(a,A)≥2^r.

Their guaranteed fraction tends to exp(−1), since binom(N−r,r)/binom(N,r) is the product of 1−r/(N−j) for 0≤j<r and N=r(r+1). The sum of the subtracted terms tends to one and the sum of their squares tends to zero.

The mean is sharp. On each input take the point of **all** labels holding T. It contains the output and avoids all omissions. All sets of tags of size at most r occur and give different points, by using a holder of the smaller set to separate distinct sets (either set works if they are incomparable). Larger sets give the empty point. With one unit on each distinct point, each full label occurs exactly 2^r times. This choice even gives an increasing contraction.

## Counting by exchanges

Here is the underlying lemma. Take all s-sets K of a finite alphabet E for some s≥1. For each K and T⊆K index an interval I(K,T). The only separation requirement is

    T⊆K′ and T′⊄K   ⇒   I(K,T) ∩ I(K′,T′) = ∅.                     (1)

Allow nonnegative block weights w_K satisfying, at every (s−1)-set B,

    Σ_{K⊇B} w_K ≥ (s+1) max_{K⊇B} w_K.                              (2)

At a point Y put L(K)={T⊆K : Y∈I(K,T)}. Let P consist of all K′ containing **any** of the T in **any** of the L(K). Then

    Σ_K w_K |L(K)| ≤ Σ_{K′∈P} w_{K′}.                               (3)

Call K active if L(K) is nonempty and put S(K)=⋃L(K) there. If K′ is active and contains some T∈L(K), it contains S(K). Indeed take any U∈L(K′). By (1), U⊆K. Reversing roles forces every member of L(K) inside K′.

For T=S(K), if present, charge w_K at K itself. For any other T∈L(K) put

    j=|S(K)−T|≥1,         R=K−(S(K)−T).

Replace the deleted j symbols by any j symbols outside K. All resulting K′ are inactive since they contain T but miss part of S(K). They are in P. Their total weight is at least binom(s,j) w_K. Indeed delete the j symbols in fixed order, replacing each immediately. At step i the (s−1)-set left has only i forbidden extensions, the original symbols deleted so far. The sum over allowed extensions is at least s+1−i times the preceding weight by (2), since each forbidden extension costs at most the maximum. Multiplying these estimates gives the falling factorial (s)_j w_K counting repetitions. Each final K′ is counted at most j! times.

For w_K positive spread its charge for T over these K′ proportionally to their weights. Each receives at most w_{K′}/binom(s,j). The different charges arriving at a fixed K′ have distinct and incomparable R. In fact every active set containing R contains S(K), hence all K=R∪S(K), so must equal K. Comparability would force the same sending K and thus the same R=K∩K′ and T=R∩S(K).

A uniformly random maximal chain of subsets of K′ contains such an R with probability 1/binom(s,j). Since at most one can lie on the chain, these probabilities sum to at most one. Thus every inactive recipient gets at most its weight in charges too. This proves (3).

For unit weights, (2) holds when |E|≥2s. By bounding the right side by binom(|E|,s), every indexed interval can then receive weight 1/binom(|E|,s) in a packing. Its total is 2^s, and restricting it to |T|=j gives binom(s,j).

## Two applications

For s=k or r, and E⊆D, take as the omissions at K,T precisely

    M(K,T) = {(b,K−b) : b∈T}.

If T⊆K′ and b∈T′−K then (b,K′−b) survives on the first input and is absent on the second. Indeed it holds T and its tag lies outside K. This proves (1).

For the **total count**, take s=k and E=D. Then n≥2k when k≥3. The preceding packing works including after the reset. At |T|=k there were no survivors already. This also gives the [layer bound](2026-12-14-omission-layers.md) at all input sizes d through |V|, where d=|V|−k.

The size threshold 2s for this uniform indexed packing cannot be reduced for any s≥2. To test it use the same tag rule with holders of size at most s−1 and alphabet size s≤n<2s, without asserting rank s. Fix one symbol p. Take Y to omit precisely the labels (b,K−b) for all K containing p and b∈K. For every such K both T=K and T=K−p hit Y. In the first case no label survives. In the second case a missing label at Y that holds T would have to come from an s-set containing T and p, necessarily K. Its tag would have to be p, which is in the union of held sets since T is nonempty. The upper endpoints contain Y too. The number of incidences is at least 2 binom(n−1,s−1)>binom(n,s). This only rules out the specified weights.

For the **occurrence test**, fix any tag a and take s=r, E=D−a, so |E|=N≥2r. Every K′∈P in (3) has (a,K′)∈Y. Indeed this label holds the T witnessing membership in P, and a lies outside the whole alphabet of those omissions. Multiply (3) by the mass on Y and sum over Y to obtain

    Σ_K w_K q(a,K) ≥ 2^r Σ_K w_K.                                    (4)

Unit weights give the claimed mean. For r=1 the indexed omissions here use a label holding nothing, allowed in the original construction. At k=2 the total and layer counts also follow directly. For labels b=(0,{1}), c=(2,{0}), e=(1,{2}) use the inputs omitting ∅, {b}, {c} and {c,e}. The top is fixed, c survives omission of b, and e survives omission of c. These intervals are disjoint with the required layer sizes.

### How many labels reach the mean bound?

Call K high if q(a,K)≥2^r. Every nonempty family of low r-sets has an (r−1)-set incident to between one and r of them. Otherwise its indicator weights would meet (2), contradicting (4).

In dimension N−r choose N vectors with every N−r independent, for instance columns of a Vandermonde matrix over the rationals. Then the exterior products on high r-sets span the whole r-th exterior power. To see this, take all low r-sets as remaining. Choose an (r−1)-set B with between one and r remaining extensions. At least N−2r+1 extensions have already been spanned, counting the initial high ones. Their extending vectors span the quotient by the vectors at B since the quotient has dimension N−2r+1 and any that many are independent there. Wedging with the vectors at B therefore spans every extension of B. Remove all its remaining extensions and repeat. Eventually all wedges are spanned. This proves the stated count by dimension.

### A prescribed label can fail

In the original example fix x=(a,A) with |A|=r≥3. The intervals forcing x admit an integral cover by at most

    2^r−binom(r,2)+1 < 2^r

points. Here T⊆A and a∉U. If T is empty take the top. If b∈T−U take the point of all labels holding b. Every survivor holds it and no missing label does. Otherwise T⊆B=U∩A and |T|≥2, since when all missing labels have the same tag they cannot hold that tag.

* For |B|≥3 take the point of all labels with tags outside B. All survivors are present and all missing labels excluded.
* For |B|=2 one has T=B. Use just one point for **all** these pairs, the set of labels holding at least two members of A. Every survivor does. Each missing label has tag in B and cannot hold both members, or any member of A outside B.

This uses at most 1+r+Σ_{j≥3}binom(r,j)+1 points. For all other intervals take the lower endpoints, which omit x. This proves a limitation for fractional or integral point covers. There is no requirement that these choices be monotone.

## Fixed coatoms and singleton witnesses

In [C025, Proposition 5.1](../research/claims/C025.pdf#page=4) we have r≥5 and m old labels, keeping just those with nonempty holder. There are t=⌈log₂ m⌉ new labels, initially copied to output. The normalization resets through input size d=m−k, chooses a single survivor on size d+1 as specified there and fixes all coatoms. The rank is k+t.

Fix a selection Z of the new labels and make the indexed omissions among the old labels. For s=k and Z nonempty use the old packing. At |T|<k the input size is at least d+2. At |T|=k the old output is empty since no label holds k symbols. Thus even at |Z|=1 the chosen singleton must be the new label. The new trace is forced throughout and the old packing remains valid. Every new label is consequently forced on intervals of packing weight 2^(k+t−1).

For Z empty discard |T|=k−1, costing k in the packing. At Z full replace the singleton T indices by all m old one-label omissions with unit weight. These fixed coatoms are mutually disjoint and outside all remaining intervals in this trace, since the top is fixed and the other inputs omit at least two labels. This gains m−k. Thus the total packing has weight at least 2^(k+t)+m−2k.

For s=r and any old tag a use (4) separately in each trace. At Z empty drop T=K, costing Σ_K w_K. At Z full drop the singleton indices, costing r Σ_K w_K. Each retained index has size at least d+2 and the hypotheses still hold. At Z full each fixed old-deletion coatom requires unit mass and lies outside all remaining intervals. For each (a,K), exactly m−1 of these coatoms contain it. Thus in (4) the new threshold is

    2^(r+t) + m−r−2.

The same spanning proof gives at least binom(N−r,r) full labels reaching this threshold at each old tag.

Still, any prescribed old label may have less than 2^(r+t) mass. For a full label lift the preceding special cover across all 2^t traces and add the fixed old-deletion coatoms. For an old label holding h<r symbols the same argument uses at most 2^h points on its forcing intervals before lifting, by taking all holders of T for each possible T. The reset and singleton choices only enlarge intervals. New-label deletion coatoms were already fixed. At most m−1 additional points contain the prescribed old label, and 2^t≥m.

## Why the proof does not apply to arbitrary labels

For an arbitrary H it is tempting to take a probability law π on (d+1)-sets W, with one winner i(W)∈H(W), and use all 2^(k−1) supersets of W. The pointwise bound one would want is

    Σ_W π(W) |{X⊇W : Y∈I(X)}| ≤ Σ_{W:i(W)∈Y} π(W).

Even d=1 can prevent every choice of π. Use seven groups of 21 labels, with group a beating a+1, a+2 and a+4 modulo seven. All cross matches follow the group tournament, with any tournament inside each group. Return all pair winners on each input. Two lost labels are impossible. Any two distinct groups beat a common group since the six ordered differences of 1,2,4 are the nonzero residues.

Take Y to be the union of any two groups. Each W inside Y contributes at least 22 hits, from Y and each Y+x with x in a common defeated group. Hence π{W⊆Y}≤1/22. The 21 group pairs together cover all W, a contradiction. The [actual absolute bound](2026-12-14-omission-tree.md) holds here.

## Checks and question

Run `python3 -B results/omission_rank_tags.py` with assertions enabled. [Script](../results/omission_rank_tags.py) · [Transcript](../results/omission_rank_tags.txt).

The checks compute endpoints directly from tag comparisons, projecting to the labels used in the indexed omissions. This tests (3) without implementing the exchange or antichain proof. With n now denoting the test alphabet size, the checks include all 4,096 projected points at n=4,s=2 and the two extreme points plus respectively 1,000, 1,000 and 500 samples at (6,3),(7,3),(9,4). Use Python's Random with seed 2271+100n+s, choose a uniform index and fill the optional bits fairly. At n>2s also test unequal weights and weights with zeros. Direct checks of the threshold examples use s=2 through 5, s≤n<2s.

For r=3 and n=13 the script constructs all six points of the prescribed-label cover and tests all 22,529 feasible pairs T,U for inputs forcing that label. For each pair use the largest possible list of omissions, all labels tagged in T and holding a subset of U. If its held union is too small the pair is infeasible. Otherwise the empty holders guarantee every requested tag. This checks every corresponding interval since a shorter list with the same T,U has the same lower endpoint and a larger upper one. No large normalized table is enumerated.

**Open.** Can one vary the inputs used above each winning set so that intersections force the exchange exclusions in (1), or otherwise pay for the repeated hits? The tag arguments apply to a family with very small disjoint packings. The general fractional, one-label and model questions remain open.
