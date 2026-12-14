# Finding a common row near one input

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof

Let V have m=k+d labels, k≥1. Let H be an increasing contraction of loss at most d, reset to ∅ through input size d. A large row is an output on an input of size at least d+1. A [successful row](2026-12-14-omission-tiling.md) is a large row contained in at least 2^(k−1) distinct large rows.

**Theorem.** Fix any (d+1)-set U. Suppose that for every (d+1)-set T differing from U by at most three swaps,

    H(T) ⊆ U    implies    |H(T)| ≥ d−1.

Then U contains a successful minimal row. The input T=U is among the tests.

The local hypothesis allows singleton rows both outside U and on inputs far from U. If every large row has size at least d−1, this applies at every U. Thus meeting all successful minimal rows requires at least k labels. [Some individual minimal rows of size d−1 can fail](2026-12-14-omission-tiling.md#the-size-threshold-is-sharp-at-every-k3). A failure of the one-label bound would require **every** U to admit a nearby T with H(T) contained in U and of size at most d−2.

For d≤2 or k≤4 use the [common-row results](2026-12-14-omission-tiling.md). Assume d≥3, k≥5. Put B=V−U and n=k−1. Suppose no successful minimal row is contained in U. It suffices for a contradiction to find any large row in U contained in 2^n different large rows. A minimal large row inside it then works.

The key consequence of the local hypothesis is that for any C⊆U of size d−2 the projection X↦H(C∪X)−C on V−C has loss at most two. Otherwise three lost labels would have empty projected output on their triple, but adjoining C gives a tested (d+1)-set. Thus when fixing any set between C and U, then varying and projecting onto B, at most two members of B are lost. Write U_i=U−i and U_{ij}=U−{i,j}.

There is an x∈B missing from H(U+x). Otherwise H(U+S) for S⊆B gives 2^n different large rows containing H(U). Fix any i∈H(U). There are at least two such i. Write

    K_i(S)=H(U_i∪S)∩B,                 S⊆B.

This loses at most two labels by the projection observation. Call x∈B weak at i when x∉K_i({x}). The weak set D_i is nonempty by the preceding choice of x. Every other label of B is strong at i and survives whenever selected in K_i. A weak x gives H(U_i+x) either U_i or U_i−a for one a∈U_i. In the latter case give x color a. In the former case call it full.

## Three different colors occur at each i

Suppose the colors at i are covered by two distinct p,q∈U_i. Put C=U−{i,p,q}. On V−C the projection H(C∪X)−C is a loss-two contraction. On each triple choose one survivor, giving priority first to B, then to i. Every triple gives a tested input on adjoining C.

If only p or only q survives in the projection, the lifted large row contains all C as well by its size. If precisely p,q survive, the triple must be p,q and some b∈B, since on i,p,q the label i survives. Hence b is weak at i and both p,q survive, so b must be full by the assumed list of colors. Its lift returns C+p+q. On all such ties choose p if C+p occurs as a large row, otherwise q if C+q occurs, and otherwise p.

Consequently for each of p,q which ever wins, there is a **fixed large row in U** contained in every lift of a triple it wins. This is C+p or C+q respectively when available. If neither occurs, the only wins among p,q are the ties assigned to p, and one uses C+p+q.

Take the union of the chosen triple winners on all inputs. It has loss at most two and is contained in the projection. If p or q is a viable root of a depth-k forced tree there, its 2^(k−1) positive leaves lift to distinct large rows containing the fixed row, since a positive leaf requires a winning triple. This contradicts our failure assumption. The two nonviable labels form a dead pair by the [loss-two tree theorem](2026-12-14-omission-tree.md#the-theorem). But p,q together with any weak x give a triple won by p or q, a contradiction. Thus at least three colors occur.

## A quarter forcing all of U_i

For an increasing contraction F, the interval of S is [F(S),S]. Disjoint intervals give different answers even when each answer may be anywhere in its interval. A match on a pair with nonempty output chooses one survivor, who beats the other. A common victim of an empty pair is a label beaten by both of its members.

Every empty pair P for K_i forces all U_i when lifted. Indeed for every a∈U_i the tested set (U_i−a)∪P has output inside U_i−a, so that output must be exactly U_i−a. Take their union.

We prove that K_i has 2^(n−2) pairwise disjoint intervals on inputs S with H(U_i∪S) containing all U_i. We also prove that K_i has at least one empty pair.

Restrict first to D_i and choose one winner for each pair with nonempty output there. If some empty pair has no common victim, the [empty-pair lemma](2026-12-14-omission-tree.md#two-smaller-tree-lemmas) gives a depth |D_i|−2 tree on witnesses containing some empty pair. Vary the selected strong labels arbitrarily. The disjoint intervals lift by monotonicity and the strong labels distinguish their own traces. This proves both claims in this case.

Suppose instead every empty pair has a common victim, including the possibility of no empty pairs. Call S⊆D_i good when each outsider in D_i beats someone in S. A color is exceptional if some vertex of that color beats no vertex outside the color. There is at most one exceptional color. Indeed two witnessing vertices from different colors would have no match and no common victim. Choose the exceptional color c if present and any occurring color c otherwise.

Guard a nonempty S if it contains a full label, a member of color c, or members of two different colors. Each guarded input forces U_i−c. Some member of every complementary pair in D_i is both good and guarded. If both sides are guarded use the [good-side property](2026-12-14-omission-upward.md#an-upward-selector-in-the-second-case) of the common-victim case. If a side is not guarded it is empty or monochrome of a different color. Its complement contains color c, and is good because every member of that other color beats someone outside it.

Use the disjoint-interval repair proof of the common-victim case on these chosen good sides. Whenever a side needs replacement its complement contains an empty pair, so that replacement forces all U_i. More explicitly, keep any chosen good side whose interval meets no other good interval. For a chosen side with a duplicate, take its complement. The proof of the [upward selector in the tree note](2026-12-14-omission-tree.md#an-arbitrary-upward-family) ensures these intervals are disjoint, since any interval meeting a replacement has input contained in that replacement, and no proper good subset has such an intersection. Thus there are 2^(|D_i|−1) disjoint intervals forcing U_i−c on lifting. This set actually occurs on U_i+x for a weak x of color c.

Again vary all strong labels, and now also vary i. On adding i the label i survives by H(U), and the intervals in the D_i projection remain disjoint by monotonicity. We get 2^n distinct large rows containing U_i−c, a contradiction. This concludes the proof of the quarter assertion. In particular the common-victim alternative is impossible on D_i for **every** choice of pair winners.

## Four slices

Fix distinct i,j∈H(U). Write R=U_{ij}, and set

    L(S)=H(R∪S)∩B,       M(S)=H(U∪S)∩B.

Both have loss at most two, including at the smaller inputs by the reset. Pointwise on B one has L⊆K_i,K_j⊆M. Each empty pair of K_i is therefore empty for L, and each L-empty pair P gives H(R∪P)=R by the size condition on this tested input. We count only large rows containing R, separating them according to the survival of i and j. Normalize all counts by 2^n.

* The slices with just j, and just i, each supply at least 1/4 by the quarter assertion at i and j respectively.
* The slice with both supplies at least 1/4 by lifting the quarter packing at i with i added. The label i survives by H(U).
* If some choice for L leaves an empty pair without a common victim, its empty-pair packing gives at least 1/4 with neither i nor j. Every empty pair lifts to all R. This finishes the proof in that case.

Hence choose pair winners for L with the all-common-victim property. Extend those choices to M. All empty pairs for M were empty for L, and the same chosen matches retain their common victims. Each of M,L therefore has an upward [selector of density at least half](2026-12-14-omission-upward.md#an-upward-selector-in-the-second-case), giving at least half the density of any imposed upward family by positive correlation.

For M impose H(U∪S)⊇U. This condition has density at least 5/8. At most two members of U are missing at H(U). Every weak x at i with a color outside that missing set forces all U on addition, by H(U) and H(U_i+x). There are at least three colors. Two different such x give density ≥3/4. Otherwise there are two missing labels a,b and also weak labels of each color a,b. Adding both of those also forces U. Together with having the one full-forcing label, this gives density ≥1/2+1/8. Thus the slice with both labels supplies at least 5/16.

For L impose the presence of an empty pair. If there are at least two different empty pairs this has density at least 3/8, giving at least 3/16 with neither label. The sum now suffices.

## The unique empty pair

Suppose L has exactly one empty pair P. It must be the only empty pair for both K_i and K_j. Let C be the nonempty set of common victims of P for the chosen pair winners of L. Each c∈C is strong at i and at j. Otherwise the two wins against c would give the unique empty pair a common victim in the corresponding weak restriction, previously excluded. Every outsider not in C beats an endpoint of P by uniqueness of the empty pair.

With neither i nor j we get at least 1/8 just by requiring P. The remaining n−2 positions have projected loss at most one since each pair among them has nonempty L output. Use the [one-loss count](../research/claims/C016.md).

Recover the missing 1/16 in the slice with j alone, using K_i. First take all sets S containing P. They give a full quarter since each outsider survives when selected, either by beating a member of P in L or by strength in K_i.

Fix c∈C. For each p∈P take additional inputs containing p,c and omitting the other member of P. Also require a fixed weak label u outside P of color different from the color of p, with any color allowed for a full p. Such a u exists since there are three colors and only two members of P. It differs from the strong label c. Therefore H(U_i∪S) retains all U_i. On B, c survives by strength and p survives by beating c. These two new groups are distinguished from each other and from the original quarter, where survival of c implies selection of c and hence survival of both members of P. The remaining n−4 positions have projected loss at most one, again since all their pairs are nonempty for L. This gives at least 2^(n−5) values per p, using one if n=4. Hence the gain is at least 1/16. The four slices sum to at least one as required.

## A minimal row in U can still fail

At any k≥5, d≥4, take a set D of size d−2, five labels a,b,c,f,r and k−3 more labels. On inputs larger than d, return each selected label outside the five. Among the five use the following rule.

* Return every winner of a selected match in the list a→c, a→f, b→c, b→f, c→f.
* Return r when a,b,r are selected.

This loses at most two labels on large inputs. When a,b are both present, r survives if selected. With c or f present both a,b survive, and without c,f only a,b are lost. Otherwise the selected match labels form a tournament, losing at most one of them plus possibly r. Thus every large row has size at least d−1. For U=D∪{a,b,r} the row R=D+r is minimal and occurs at U. Whenever an output contains R its trace on a,b,c,f is ∅, {a,b} or {a,b,c}, all attainable independently of the k−3 other labels. Thus just 3·2^(k−3) rows contain R.

One may even change the answer at D∪{r,c,f} to {c}, and at an input of size d+1 containing a and four labels outside U including c to {a}, choosing all remaining labels there inside U. Both changes shrink a row on the first large layer and preserve all hypotheses. The first input is nearby and has an output outside U. The second is four swaps away and its output is inside U. Neither change affects the count for R or its minimality. This shows why the theorem finds some successful row in U without specifying which one.

## Scope and checks

[Direct checks](../results/omission_rank_local.py) · [Transcript](../results/omission_rank_local.txt). Run `python3 -B results/omission_rank_local.py` with Python 3.11 or later and assertions enabled. It counts the actual containment frequencies for these examples before and after the two changes for k=5 through 8 and d=4 through 6. A further 288 tables with seed 174486 test the local hypothesis at k=5 through 7 and d=3 through 5. These finite controls use no decomposition from the proof.

**Open.** Does every U contain a successful minimal row when the tested outputs inside U can be smaller? At a first failing rank for the uniform count, a failure on the fewest labels has [every singleton row](2026-12-14-omission-quotient.md#what-this-forces-at-a-first-failure). One needs a way to handle small outputs, or a different argument giving a single successful row somewhere.
